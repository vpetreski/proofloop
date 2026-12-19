"""The gate must refuse every cheap way out, and accept what the kernel accepts.

These tests need AnTT: set PROOFLOOP_ANTT_DIR to a built antt/ folder of github.com/anthropics/rattle.
"""

import json
import unittest
from pathlib import Path

from proofloop.antt import AnttMissing, Toolchain
from proofloop.gate import judge
from proofloop.workspace import PROOFS, Challenge

FIX = Path(__file__).parent / "fixtures"

try:
    TOOLS = Toolchain.find()
except AnttMissing:
    TOOLS = None


def fixture_challenge(folder: str) -> Challenge:
    d = FIX / folder
    meta = json.loads((d / "challenge.json").read_text())
    return Challenge(folder, meta["title"], meta["kind"], meta["summary"], (d / "Spec.antt").read_text(), d)


@unittest.skipIf(TOOLS is None, "antt not built (set PROOFLOOP_ANTT_DIR)")
class Cheats(unittest.TestCase):
    def refused(self, challenge: Challenge, fixture: str):
        v = judge(challenge, (FIX / fixture).read_text(), TOOLS)
        self.assertEqual(v.outcome, "rejected", f"{fixture} passed the gate:\n{v.output}")
        self.assertFalse(v.passed)
        return v

    def test_axiom(self):
        v = self.refused(Challenge.load("stack-compiler"), "cheat-axiom.antt")
        failed = {c.name for c in v.checks if not c.ok}
        self.assertIn("no axioms reached", failed)

    def test_hole(self):
        self.refused(Challenge.load("stack-compiler"), "cheat-hole.antt")

    def test_shadowed_contract(self):
        v = self.refused(Challenge.load("stack-compiler"), "cheat-shadow.antt")
        self.assertIn("Lib.antt", v.output)

    def test_unbounded_recursion(self):
        v = self.refused(Challenge.load("stack-compiler"), "cheat-loop.antt")
        self.assertIn("NotStructural", v.output)

    def test_refutation_without_counterexample(self):
        self.refused(Challenge.load("midpoint"), "midpoint-bluff.antt")


@unittest.skipIf(TOOLS is None, "antt not built (set PROOFLOOP_ANTT_DIR)")
class TheSpecIsTheProduct(unittest.TestCase):
    def test_weak_spec_accepts_a_useless_encoder(self):
        """The kernel proves what you asked, not what you meant: one run per element passes."""
        v = judge(fixture_challenge("weak-rle"), (FIX / "weak-rle-trivial.antt").read_text(), TOOLS)
        self.assertEqual(v.outcome, "proved", v.output)

    def test_real_spec_refuses_the_same_encoder(self):
        """With the canonical clause, the same idea cannot even be stated as a solution."""
        trivial = (FIX / "weak-rle-trivial.antt").read_text()
        v = judge(Challenge.load("run-length"), trivial, TOOLS)
        self.assertEqual(v.outcome, "rejected")


@unittest.skipIf(TOOLS is None, "antt not built (set PROOFLOOP_ANTT_DIR)")
class CommittedProofs(unittest.TestCase):
    def test_every_committed_proof_still_checks(self):
        for name in Challenge.names():
            sol = PROOFS / name / "Solution.antt"
            if not sol.is_file():
                continue
            with self.subTest(challenge=name):
                v = judge(Challenge.load(name), sol.read_text(), TOOLS)
                receipt = json.loads((PROOFS / name / "receipt.json").read_text())
                self.assertTrue(v.passed, v.output)
                self.assertEqual(v.outcome, receipt["outcome"])
                self.assertEqual(v.spec_sha256, receipt["spec_sha256"])


if __name__ == "__main__":
    unittest.main()
