"""propose → check → feed back, until the kernel accepts or the rounds run out."""

from __future__ import annotations

import json
import re
import shutil
import sys
import time
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path

from .agent import Claude
from .antt import Checker, Toolchain
from .gate import judge
from .workspace import PROOFS, ROOT, SOLUTION_STUB, Challenge, Workspace, lib_for, sha256

RUNS = ROOT / "runs"
BENCH = ROOT / "bench"

SUMMARY = re.compile(r"src/Solution\.antt: (\d+) declaration\(s\) admitted, (\d+) rejected, (\d+) with holes")
ERROR = re.compile(r"^src/Solution\.antt:\d+:\d+: (?!warning|note)(\w+):", re.M)


def tty(code: str, text: str) -> str:
    return f"\033[{code}m{text}\033[0m" if sys.stdout.isatty() else text


@dataclass
class Round:
    round: int
    kernel_exit: int
    admitted: int
    rejected: int
    holes: int
    errors: list[str]
    model_seconds: float
    kernel_seconds: float
    tokens_in: int | None
    tokens_out: int | None
    cost_usd: float | None
    note: str = ""

    @property
    def status(self) -> str:
        if self.note:
            return self.note
        if self.rejected:
            return f"rejected ({self.rejected})"
        if self.holes:
            return f"{self.holes} hole(s) left"
        return "accepted" if self.kernel_exit == 0 else f"exit {self.kernel_exit}"


@dataclass
class Result:
    challenge: str
    outcome: str
    rounds: list[Round] = field(default_factory=list)
    receipt: dict | None = None
    run_dir: Path | None = None


def scrub(text: str) -> str:
    """Run records are meant to be published: keep the home folder's path out of them."""
    return text.replace(str(Path.home()), "~")


def parse(output: str) -> tuple[int, int, int, list[str]]:
    m = SUMMARY.search(output)
    admitted, rejected, holes = (int(m.group(i)) for i in (1, 2, 3)) if m else (0, 0, 0)
    errors = ERROR.findall(output)
    if any(e in ("Parse", "Layout") for e in errors):
        rejected = max(rejected, len(errors))  # a parse error voids the whole file
    return admitted, rejected, holes, errors


def run(challenge: Challenge, tools: Toolchain, model: str, effort: str | None, max_rounds: int,
        bench: bool = False) -> Result:
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    run_dir = (BENCH / model / "runs" if bench else RUNS) / challenge.name / stamp
    run_dir.mkdir(parents=True)
    work = run_dir / "work"
    claude = Claude(tools, model, effort)
    checker = Checker(tools)
    result = Result(challenge=challenge.name, outcome="gave up", run_dir=run_dir)

    stub = SOLUTION_STUB[challenge.kind]
    lib, _ = lib_for(challenge, stub)
    prompt = Claude.first_prompt(challenge, lib, stub)
    last = stub
    started = time.monotonic()
    print(tty("1", f"\n▌ proofloop · {challenge.title}"), f"({challenge.kind}, model {model})")
    print(tty("2", f"  spec sha256 {sha256(challenge.spec)[:16]}…  max {max_rounds} rounds"))

    for n in range(1, max_rounds + 1):
        print(tty("36", f"\n  round {n:>2}") + "  claude is writing src/Solution.antt …", flush=True)
        prop = claude.ask(prompt, cwd=run_dir)
        (run_dir / f"round-{n:02d}.model.md").write_text(scrub(prop.text))
        if prop.solution is None:
            rnd = Round(n, -1, 0, 0, 0, [], prop.seconds, 0.0, prop.tokens_in, prop.tokens_out, prop.cost_usd,
                        note="no antt block")
            result.rounds.append(rnd)
            print(tty("33", "           no ```antt block in the answer; asking again"))
            prompt = Claude.again_prompt(n + 1, last, -1, "(no fenced antt block in your answer)",
                                         "Your answer had no ```antt block. ")
            continue
        sol = prop.solution
        (run_dir / f"round-{n:02d}.antt").write_text(sol)
        Workspace(work, challenge, tools).write(sol)
        chk = checker.check(work, allow_holes=True)
        (run_dir / f"round-{n:02d}.kernel.txt").write_text(scrub(chk.text))
        admitted, rejected, holes, errors = parse(chk.text)
        rnd = Round(n, chk.exit, admitted, rejected, holes, errors, prop.seconds, chk.seconds,
                    prop.tokens_in, prop.tokens_out, prop.cost_usd)
        result.rounds.append(rnd)
        first = errors[0] if errors else ""
        colour = "32" if (chk.exit == 0 and not rejected and not holes) else ("33" if holes and not rejected else "31")
        print(f"           model {prop.seconds:5.1f}s · kernel {chk.seconds:4.2f}s · "
              + tty(colour, rnd.status) + (f" · first error: {first}" if first else ""))

        if chk.exit == 0 and not rejected and not holes:
            verdict = judge(challenge, sol, tools)
            for c in verdict.checks:
                mark = tty("32", "✓") if c.ok else tty("31", "✗")
                print(f"           {mark} {c.name}" + (f"  ({c.detail})" if c.detail and not c.ok else ""))
            if verdict.passed:
                result.outcome = verdict.outcome
                receipt = receipt_for(challenge, verdict, result.rounds, model, effort, time.monotonic() - started)
                result.receipt = receipt
                (run_dir / "receipt.json").write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n")
                dest = (BENCH / model / "proofs" if bench else PROOFS) / challenge.name
                dest.mkdir(parents=True, exist_ok=True)
                (dest / "Solution.antt").write_text(sol)
                (dest / "receipt.json").write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n")
                word = "PROVED" if verdict.outcome == "proved" else "REFUTED (the negation is proved)"
                print(tty("1;32", f"\n  ■ {word}") + f" in {n} round(s), {time.monotonic() - started:.0f}s. "
                      f"Kernel verdict: {verdict.kernel_verdict}. Receipt: {dest.relative_to(ROOT)}/receipt.json")
                shutil.rmtree(work, ignore_errors=True)
                return result
            failed = "\n".join(f"- {c.name}: {c.detail}" for c in verdict.checks if not c.ok)
            prompt = Claude.again_prompt(n + 1, sol, chk.exit, chk.text + "\n\nThe gate refused it:\n" + failed)
        else:
            nudge = ""
            if holes and not rejected:
                nudge = "No errors, only holes: fill them. "
            prompt = Claude.again_prompt(n + 1, sol, chk.exit, chk.text, nudge)
        last = sol

    shutil.rmtree(work, ignore_errors=True)
    print(tty("1;31", f"\n  ■ NOT PROVED after {max_rounds} rounds.") + " Nothing is claimed.")
    outcome = {"challenge": challenge.name, "outcome": "gave up", "model": model, "effort": effort,
               "max_rounds": max_rounds, "wall_seconds": round(time.monotonic() - started, 1),
               "rounds": [r.__dict__ | {"status": r.status} for r in result.rounds]}
    (run_dir / "outcome.json").write_text(json.dumps(outcome, indent=2) + "\n")
    return result


def receipt_for(ch: Challenge, verdict, rounds: list[Round], model: str, effort: str | None,
                seconds: float) -> dict:
    v = verdict.to_dict()
    return {
        "challenge": ch.name,
        "title": ch.title,
        "kind": ch.kind,
        "outcome": verdict.outcome,
        "checked_at": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "model": model,
        "effort": effort,
        "rounds": [r.__dict__ | {"status": r.status} for r in rounds],
        "round_count": len(rounds),
        "wall_seconds": round(seconds, 1),
        "tokens_in": sum(r.tokens_in or 0 for r in rounds),
        "tokens_out": sum(r.tokens_out or 0 for r in rounds),
        "gate": [c for c in v["checks"]],
        "kernel_verdict": v["kernel_verdict"],
        "kernel_build": v["kernel_build"],
        "rattle_commit": v["rattle_commit"],
        "spec_sha256": v["spec_sha256"],
        "solution_sha256": v["solution_sha256"],
        "statement_sha256": v["statement_sha256"],
    }
