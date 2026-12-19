"""The gate: the only place a verdict is made, and it is made by the kernel.

A model under pressure to pass will try the cheap ways out: leave a hole, add an axiom, weaken the
statement, edit the harness. Each check below closes one of them. None of them reads the proof.
"""

from __future__ import annotations

import re
import tempfile
from dataclasses import asdict, dataclass, field
from pathlib import Path

from .antt import Checker, Toolchain
from .workspace import Challenge, Workspace, lib_for, sha256

# Words that never belong in a solution. The kernel report is the real check for axioms;
# this only gives a clear refusal before the checker runs.
FORBIDDEN = [
    (re.compile(r"^\s*(pub\s+)?axiom\b", re.M), "declares an axiom"),
    (re.compile(r"^\s*(pub\s+)?postulate\b", re.M), "declares a postulate"),
    (re.compile(r"\{-#|#\["), "carries a pragma or attribute"),
    (re.compile(r"^\s*(pub\s+)?mod\s+\w+\s*$", re.M), "declares a submodule file"),
]


@dataclass
class Check:
    name: str
    ok: bool
    detail: str = ""


@dataclass
class Verdict:
    challenge: str
    outcome: str  # proved | refuted | rejected
    checks: list[Check] = field(default_factory=list)
    kernel_verdict: str = ""
    kernel_build: str | None = None
    rattle_commit: str | None = None
    spec_sha256: str = ""
    solution_sha256: str = ""
    statement_sha256: str = ""
    statement: str = ""
    seconds: float = 0.0
    output: str = ""

    @property
    def passed(self) -> bool:
        return self.outcome in ("proved", "refuted")

    def to_dict(self) -> dict:
        d = asdict(self)
        d["passed"] = self.passed
        return d


def _axioms(report_raw: dict | None) -> list[str]:
    found: list[str] = []

    def walk(node):
        if isinstance(node, dict):
            for key, value in node.items():
                if key in ("axioms",) and isinstance(value, list):
                    found.extend(str(v.get("name", v)) if isinstance(v, dict) else str(v) for v in value)
                else:
                    walk(value)
        elif isinstance(node, list):
            for item in node:
                walk(item)

    walk(report_raw or {})
    return sorted(set(found))


def judge(challenge: Challenge, solution: str, tools: Toolchain, workdir: Path | None = None,
          slow_kernel: bool = False) -> Verdict:
    """Seal the solution next to the frozen spec and harness, and let AnTT decide."""
    checker = Checker(tools)
    tmp = None
    if workdir is None:
        tmp = tempfile.TemporaryDirectory(prefix=f"proofloop-{challenge.name}-")
        workdir = Path(tmp.name)
    ws = Workspace(workdir, challenge, tools)
    frozen = ws.write(solution)
    _, meaning = lib_for(challenge, solution)
    v = Verdict(
        challenge=challenge.name,
        outcome="rejected",
        rattle_commit=tools.rattle_commit,
        spec_sha256=sha256(challenge.spec),
        solution_sha256=sha256(solution),
    )

    # 1. Nothing forbidden in the model's text.
    bad = [why for rx, why in FORBIDDEN if rx.search(solution)]
    v.checks.append(Check("no axioms, postulates or pragmas in Solution.antt", not bad, "; ".join(bad)))

    # 2. The kernel: no holes allowed, no cache trusted.
    run = checker.check(workdir, allow_holes=False)
    v.output = run.text
    v.seconds = run.seconds
    v.checks.append(Check("antt check src (no holes, no cache) exits 0", run.exit == 0, f"exit {run.exit}"))

    # 3. The report: exactly "accepted", with no axiom anywhere it rests on.
    rep = checker.report(workdir)
    v.kernel_verdict = rep.verdict
    v.kernel_build = rep.kernel_build
    axioms = _axioms(rep.raw)
    v.checks.append(Check('antt report verdict is "accepted"', rep.verdict == "accepted", rep.verdict))
    v.checks.append(Check("no axioms reached", not axioms, ", ".join(axioms)))

    # 4. The frozen files are still the frozen files after the check ran.
    after = ws.hashes()
    v.checks.append(Check(
        "spec, harness and project file unchanged",
        after == frozen and after["src/Spec.antt"] == sha256(challenge.spec),
        "" if after == frozen else "a frozen file changed",
    ))

    # 5. Optionally, a second kernel: the slow one, whose rules were verified (Linux only).
    if slow_kernel:
        slow = checker.recheck_slow(workdir)
        v.checks.append(Check("slow kernel (antt-core --kernel proved) rechecks the core terms", slow.exit == 0,
                              f"exit {slow.exit}" + ("" if slow.exit == 0 else ": " + slow.text[-400:])))

    # 6. What exactly was proved: the elaborated statement, for the receipt.
    v.statement = checker.statement(workdir, challenge.target)
    v.statement_sha256 = sha256(v.statement)

    if all(c.ok for c in v.checks):
        v.outcome = meaning
    if tmp is not None:
        tmp.cleanup()
    return v
