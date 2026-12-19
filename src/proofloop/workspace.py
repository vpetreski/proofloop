"""Challenges and the sealed workspace a solution is checked in."""

from __future__ import annotations

import hashlib
import json
import re
import shutil
from dataclasses import dataclass
from pathlib import Path

from .antt import Toolchain

ROOT = Path(__file__).resolve().parents[2]
CHALLENGES = ROOT / "challenges"
PROOFS = ROOT / "proofs"

# The harness file. It is written by proofloop, never by the model: it is what makes
# "the solution has the type the spec asks for" a question for the kernel.
LIB_CONTRACT = """\
pub mod Spec
pub mod Solution

from challenge.Spec use Contract
from challenge.Solution use solution

verdict : Contract
verdict = solution
"""

# A claim may be true or false. The model either proves it or proves its negation;
# both are kernel-checked, so even "no" comes with a proof.
LIB_PROVED = """\
pub mod Spec
pub mod Solution

from challenge.Spec use Claim
from challenge.Solution use proof

verdict : Claim
verdict = proof
"""

LIB_REFUTED = """\
pub mod Spec
pub mod Solution

from challenge.Spec use Claim
from challenge.Solution use refutation

verdict : Claim → ⊥
verdict = refutation
"""

SOLUTION_STUB = {
    "contract": "from challenge.Spec use Contract\n\npub solution : Contract\nsolution = ?todo\n",
    "claim": "from challenge.Spec use Claim\n\npub proof : Claim\nproof = ?todo\n",
}


def sha256(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


@dataclass
class Challenge:
    name: str
    title: str
    kind: str  # "contract" | "claim"
    summary: str
    spec: str
    path: Path

    @classmethod
    def load(cls, name: str) -> "Challenge":
        path = CHALLENGES / name
        meta = json.loads((path / "challenge.json").read_text())
        return cls(
            name=name,
            title=meta["title"],
            kind=meta["kind"],
            summary=meta["summary"],
            spec=(path / "Spec.antt").read_text(),
            path=path,
        )

    @staticmethod
    def names() -> list[str]:
        found = [p for p in CHALLENGES.iterdir() if (p / "challenge.json").is_file()]
        return [p.name for p in sorted(found, key=lambda p: (json.loads((p / "challenge.json").read_text())
                                                              .get("order", 99), p.name))]

    @property
    def target(self) -> str:
        return "Contract" if self.kind == "contract" else "Claim"


def lib_for(challenge: Challenge, solution: str) -> tuple[str, str]:
    """The frozen harness that fits this solution, and what a pass would mean."""
    if challenge.kind == "contract":
        return LIB_CONTRACT, "proved"
    if re.search(r"^pub\s+refutation\b", solution, re.M):
        return LIB_REFUTED, "refuted"
    return LIB_PROVED, "proved"


def project_file(tools: Toolchain) -> str:
    return json.dumps(
        {
            "name": "challenge",
            "mounts": {"std": str(tools.lib), "native": str(tools.native)},
            "native-extensions": ["nat"],
        },
        indent=2,
    ) + "\n"


@dataclass
class Workspace:
    root: Path
    challenge: Challenge
    tools: Toolchain

    def write(self, solution: str) -> dict[str, str]:
        """Lay out a fresh workspace. Returns the sha256 of every frozen file."""
        if self.root.exists():
            shutil.rmtree(self.root)
        (self.root / "src").mkdir(parents=True)
        lib, _ = lib_for(self.challenge, solution)
        frozen = {
            "antt-project.json": project_file(self.tools),
            "src/Lib.antt": lib,
            "src/Spec.antt": self.challenge.spec,
        }
        for rel, text in frozen.items():
            (self.root / rel).write_text(text)
        (self.root / "src" / "Solution.antt").write_text(solution)
        return {rel: sha256(text) for rel, text in frozen.items()}

    def hashes(self) -> dict[str, str]:
        return {
            rel: sha256((self.root / rel).read_text())
            for rel in ("antt-project.json", "src/Lib.antt", "src/Spec.antt")
        }
