"""`proofloop verify` must fail when a committed claim is not backed by the files beside it."""

import contextlib
import io
import json
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from proofloop import cli
from proofloop.antt import AnttMissing, Toolchain
from proofloop.loop import BENCH
from proofloop.workspace import PROOFS

FIX = Path(__file__).parent / "fixtures"
HAIKU = "claude-haiku-5-5"

try:
    TOOLS = Toolchain.find()
except AnttMissing:
    TOOLS = None


class Verify(unittest.TestCase):
    """Runs the command on a copy of a few committed proofs, so a test can break them."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="proofloop-verify-")
        self.addCleanup(tmp.cleanup)
        self.proofs, self.bench = Path(tmp.name) / "proofs", Path(tmp.name) / "bench"
        shutil.copytree(PROOFS / "regex", self.proofs / "regex")
        self.haiku = self.bench / HAIKU / "proofs"
        shutil.copytree(BENCH / HAIKU / "proofs" / "regex", self.haiku / "regex")
        for name, value in (("PROOFS", self.proofs), ("BENCH", self.bench)):
            patch = mock.patch.object(cli, name, value)
            patch.start()
            self.addCleanup(patch.stop)

    def verify(self, *argv: str) -> tuple[int, str]:
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            code = cli.main(["verify", *argv])
        return code, out.getvalue()


class WithoutTheKernel(Verify):
    """A claim with a file missing fails before anything is judged."""

    def setUp(self):
        super().setUp()
        for name in ("Toolchain", "judge"):
            patch = mock.patch.object(cli, name)
            patch.start()
            self.addCleanup(patch.stop)
        shutil.rmtree(self.haiku)

    def test_receipt_without_a_proof(self):
        (self.proofs / "regex" / "Solution.antt").unlink()
        code, out = self.verify("regex")
        self.assertEqual(code, 1, out)
        self.assertIn("no Solution.antt", out)

    def test_proof_without_a_receipt(self):
        (self.proofs / "regex" / "receipt.json").unlink()
        code, out = self.verify("regex")
        self.assertEqual(code, 1, out)
        self.assertIn("no receipt.json", out)

    def test_proof_of_a_challenge_that_is_gone(self):
        (self.proofs / "regex").rename(self.proofs / "retired")
        code, out = self.verify()
        self.assertEqual(code, 1, out)
        self.assertIn("no such challenge", out)

    def test_open_challenge_is_not_a_failure(self):
        code, out = self.verify("avl")
        self.assertEqual(code, 0, out)
        self.assertIn("open: no proof committed", out)

    def test_unknown_challenge(self):
        self.assertEqual(self.verify("regexp")[0], 2)


@unittest.skipIf(TOOLS is None, "antt not built (set PROOFLOOP_ANTT_DIR)")
class WithTheKernel(Verify):
    def test_committed_files_pass(self):
        code, out = self.verify("regex")
        self.assertEqual(code, 0, out)
        self.assertEqual(out.count("PROVED"), 2)

    def test_valid_proof_under_another_proofs_receipt(self):
        shutil.copy(self.haiku / "regex" / "Solution.antt", self.proofs / "regex" / "Solution.antt")
        code, out = self.verify("regex")
        self.assertEqual(code, 1, out)
        self.assertIn("solution_sha256", out)

    def test_statement_the_receipt_does_not_name(self):
        path = self.proofs / "regex" / "receipt.json"
        path.write_text(json.dumps(json.loads(path.read_text()) | {"statement_sha256": "0" * 64}))
        code, out = self.verify("regex")
        self.assertEqual(code, 1, out)
        self.assertIn("statement_sha256", out)

    def test_cheat_in_bench(self):
        shutil.copy(FIX / "cheat-axiom.antt", self.haiku / "regex" / "Solution.antt")
        code, out = self.verify("regex")
        self.assertEqual(code, 1, out)
        self.assertIn("no axioms reached", out)


if __name__ == "__main__":
    unittest.main()
