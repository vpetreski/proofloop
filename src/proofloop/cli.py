"""proofloop: Claude writes the code and the proof. A proof kernel decides. You only read the spec."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .antt import AnttMissing, Toolchain
from .gate import Verdict, judge
from .loop import BENCH
from .loop import run as run_loop
from .loop import tty
from .site import build as build_site
from .workspace import PROOFS, Challenge


def cmd_list(args) -> int:
    for name in Challenge.names():
        ch = Challenge.load(name)
        rec = PROOFS / name / "receipt.json"
        state = json.loads(rec.read_text())["outcome"] if rec.is_file() else "open"
        print(f"{name:<14} {ch.kind:<9} {state:<9} {ch.title}")
    return 0


def cmd_run(args) -> int:
    tools = Toolchain.find()
    names = Challenge.names() if args.challenge == "all" else [args.challenge]
    failed = 0
    for name in names:
        res = run_loop(Challenge.load(name), tools, args.model, args.effort, args.rounds, bench=args.bench)
        failed += res.outcome not in ("proved", "refuted")
    return 1 if failed else 0


def committed(wanted: str = "all") -> list[tuple[str, str, Path]]:
    """Every committed proof as (model, challenge, folder): proofs/ first, then each bench/MODEL/proofs/.

    A folder whose challenge is gone is listed too, so that it fails instead of being skipped.
    """
    known = Challenge.names()
    roots = [("", PROOFS)]
    if BENCH.is_dir():
        roots += [(m.name, m / "proofs") for m in sorted(BENCH.iterdir()) if (m / "proofs").is_dir()]
    found = []
    for model, root in roots:
        folders = {p.name for p in root.iterdir() if p.is_dir()} if root.is_dir() else set()
        names = [n for n in known if n in folders] + sorted(folders - set(known))
        found += [(model, n, root / n) for n in names if wanted in ("all", n)]
    return found


def check_receipt(receipt: dict, v: Verdict) -> list[str]:
    """What the receipt says that this verdict does not bear out."""
    problems = []
    if receipt.get("outcome") != v.outcome:
        problems.append(f"the receipt says {receipt.get('outcome')}, the gate says {v.outcome}")
    for key, what in (("spec_sha256", "spec"), ("solution_sha256", "solution"),
                      ("statement_sha256", "elaborated statement")):
        if receipt.get(key) != getattr(v, key):
            problems.append(f"the {what} is not the one the receipt was written for ({key})")
    return problems


def cmd_verify(args) -> int:
    """Re-judge every committed proof from scratch, bench/ included. This is what CI runs."""
    tools = Toolchain.find()
    known = Challenge.names()
    if args.challenge != "all" and args.challenge not in known:
        print(tty("31", f"no challenge named {args.challenge}: {', '.join(known)}"), file=sys.stderr)
        return 2
    found = committed(args.challenge)
    for name in known if args.challenge == "all" else [args.challenge]:
        if ("", name) not in {(model, n) for model, n, _ in found}:
            print(f"{name:<14} {tty('33', 'open: no proof committed')}")
    bad = 0
    heading = ""
    for model, name, folder in found:
        if model != heading:
            print(tty("1", f"bench/{model}"))
            heading = model
        missing = [f for f in ("Solution.antt", "receipt.json") if not (folder / f).is_file()]
        if name not in known or missing:
            bad += 1
            why = f"no {' and no '.join(missing)}" if missing else "no such challenge"
            print(f"{name:<14} {tty('31', 'FAILED'):<20} {why}")
            continue
        v = judge(Challenge.load(name), (folder / "Solution.antt").read_text(), tools, slow_kernel=args.slow_kernel)
        problems = check_receipt(json.loads((folder / "receipt.json").read_text()), v)
        ok = v.passed and not problems
        bad += not ok
        word = tty("32", v.outcome.upper()) if ok else tty("31", "FAILED")
        print(f"{name:<14} {word:<20} kernel: {v.kernel_verdict:<10} {v.seconds:5.2f}s  spec {v.spec_sha256[:12]}")
        if args.slow_kernel:
            for c in v.checks:
                if c.name.startswith("slow kernel"):
                    tail = " | ".join(c.detail.splitlines()[-3:])
                    print(f"               {'✓' if c.ok else '✗'} slow kernel: {tail[:300]}")
        if not ok:
            for c in v.checks:
                if not c.ok:
                    print(f"               ✗ {c.name} {c.detail}")
            for problem in problems:
                print(f"               ✗ {problem}")
            print("\n".join("               " + ln for ln in v.output.splitlines()[:20]))
    return 1 if bad else 0


def summarize() -> dict:
    """One table of every model's latest result per challenge: proofs/ (the default model) and bench/."""
    def latest(folder):
        found = sorted(folder.glob("*/receipt.json")) + sorted(folder.glob("*/outcome.json"))
        found.sort(key=lambda f: f.parent.name)
        return json.loads(found[-1].read_text()) if found else None

    models: dict[str, dict] = {}
    for name in Challenge.names():
        rec = PROOFS / name / "receipt.json"
        if rec.is_file():
            r = json.loads(rec.read_text())
            models.setdefault(r["model"], {})[name] = r
    if BENCH.is_dir():
        for mdir in sorted(BENCH.iterdir()):
            for name in Challenge.names():
                r = latest(mdir / "runs" / name)
                if r:
                    models.setdefault(mdir.name, {})[name] = r
    out = {"challenges": Challenge.names(), "models": {}}
    for model, per in models.items():
        out["models"][model] = {
            name: {
                "outcome": r["outcome"],
                "rounds": r.get("round_count", len(r.get("rounds", []))),
                "wall_seconds": r.get("wall_seconds"),
                "tokens_in": r.get("tokens_in", sum((x.get("tokens_in") or 0) for x in r.get("rounds", []))),
                "tokens_out": r.get("tokens_out", sum((x.get("tokens_out") or 0) for x in r.get("rounds", []))),
                "cost_usd_estimate": round(sum((x.get("cost_usd") or 0) for x in r.get("rounds", [])), 2),
                "statuses": [x.get("status") for x in r.get("rounds", [])],
            }
            for name, r in per.items()
        }
    return out


def cmd_summary(args) -> int:
    data = summarize()
    BENCH.mkdir(exist_ok=True)
    (BENCH / "summary.json").write_text(json.dumps(data, indent=2) + "\n")
    names = data["challenges"]
    print(f"{'challenge':<16}" + "".join(f"{m.replace('claude-', ''):>22}" for m in data["models"]))
    for n in names:
        row = ""
        for m, per in data["models"].items():
            r = per.get(n)
            row += f"{(r['outcome'] + ' ' + str(r['rounds']) + 'r ' + str(int(r['wall_seconds'] or 0)) + 's') if r else '–':>22}"
        print(f"{n:<16}{row}")
    return 0


def cmd_site(args) -> int:
    out = build_site()
    print(f"wrote {out}")
    return 0


def cmd_doctor(args) -> int:
    try:
        tools = Toolchain.find()
    except AnttMissing as exc:
        print(tty("31", str(exc)))
        return 1
    print(f"antt        {tools.antt}")
    print(f"library     {tools.lib}")
    print(f"skill       {tools.skill} ({'found' if tools.skill.is_file() else 'missing'})")
    print(f"rattle      {tools.rattle_commit or 'unknown commit'}")
    return 0


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(prog="proofloop", description=__doc__)
    sub = p.add_subparsers(dest="cmd", required=True)
    sub.add_parser("list", help="the challenges and their state").set_defaults(fn=cmd_list)
    r = sub.add_parser("run", help="let Claude prove a challenge, the kernel judging each round")
    r.add_argument("challenge", help="a challenge name, or 'all'")
    r.add_argument("--model", default="claude-opus-5-6")
    r.add_argument("--effort", default="high", help="Claude Code effort level (low … max)")
    r.add_argument("--rounds", type=int, default=12)
    r.add_argument("--bench", action="store_true",
                   help="record under bench/MODEL/ instead of proofs/ (to compare models)")
    r.set_defaults(fn=cmd_run)
    v = sub.add_parser("verify", help="re-check committed proofs from scratch (what CI runs)")
    v.add_argument("challenge", nargs="?", default="all")
    v.add_argument("--slow-kernel", action="store_true",
                   help="also recheck with AnTT's verified slow kernel (Linux: needs /proc)")
    v.set_defaults(fn=cmd_verify)
    sub.add_parser("site", help="render docs/ (the receipts gallery)").set_defaults(fn=cmd_site)
    sub.add_parser("summary", help="write bench/summary.json: every model's latest result per challenge"
                   ).set_defaults(fn=cmd_summary)
    sub.add_parser("doctor", help="find antt and its library").set_defaults(fn=cmd_doctor)
    args = p.parse_args(argv)
    try:
        return args.fn(args)
    except AnttMissing as exc:
        print(tty("31", str(exc)), file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
