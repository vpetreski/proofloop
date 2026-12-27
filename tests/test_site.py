"""What the README, the site and bench/summary.json say must be what the receipts say. No AnTT needed."""

import json
import re
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from proofloop import site
from proofloop.cli import summarize
from proofloop.loop import BENCH
from proofloop.site import model_order
from proofloop.workspace import PROOFS, ROOT


class PublishedClaims(unittest.TestCase):
    def test_summary_is_current(self):
        self.assertEqual(json.loads((BENCH / "summary.json").read_text()), summarize(),
                         "run `proofloop summary` and commit bench/summary.json")

    def test_site_is_current(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(site, "DOCS", Path(tmp)):
            site.build()
            built = {p.name: p.read_text() for p in Path(tmp).glob("*.html")}
        committed = {p.name: p.read_text() for p in (ROOT / "docs").glob("*.html")}
        self.assertEqual(sorted(built), sorted(committed))
        for name, text in built.items():
            self.assertTrue(text == committed[name], f"docs/{name} is stale: run `proofloop site` and commit docs/")

    def test_every_result_in_the_summary_has_its_proof(self):
        """The summary reads bench/MODEL/runs; what `proofloop verify` judges is bench/MODEL/proofs."""
        for model, results in summarize()["models"].items():
            for name, result in results.items():
                if result["outcome"] not in ("proved", "refuted"):
                    continue
                with self.subTest(model=model, challenge=name):
                    found = [json.loads(path.read_text())
                             for path in (PROOFS / name / "receipt.json", BENCH / model / "proofs" / name / "receipt.json")
                             if path.is_file()]
                    self.assertIn((model, result["outcome"], result["rounds"]),
                                  [(r["model"], r["outcome"], r["round_count"]) for r in found])

    def test_readme_table(self):
        rows = [[cell.strip() for cell in line.strip("|").split("|")]
                for line in (ROOT / "README.md").read_text().splitlines() if line.startswith("|")]
        head = next(row for row in rows if row[0] == "Challenge")
        models = ["claude-" + re.sub(r"[ .]", "-", title.lower()) for title in head[2:]]
        table = {}
        for row in rows:
            link = re.match(r"\[`([\w-]+)`\]\(challenges/", row[0])
            if link:
                table[link[1]] = {model: cell.replace("*", "") for model, cell in zip(models, row[2:], strict=True)}
        summary = summarize()
        expected = {name: {model: f"{summary['models'][model][name]['outcome']} · {summary['models'][model][name]['rounds']}"
                           for model in models}
                    for name in summary["challenges"]}
        self.assertEqual(table, expected)


class ModelOrder(unittest.TestCase):
    def test_line_then_newest_version(self):
        models = ["claude-haiku-5-5", "claude-sonnet-5-5", "claude-opus-5-5", "other-model",
                  "claude-sonnet-5-6", "claude-opus-5-6"]
        self.assertEqual(sorted(models, key=model_order),
                         ["claude-opus-5-6", "claude-opus-5-5", "claude-sonnet-5-6", "claude-sonnet-5-5",
                          "claude-haiku-5-5", "other-model"])


if __name__ == "__main__":
    unittest.main()
