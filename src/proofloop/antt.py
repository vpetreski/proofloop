"""A thin wrapper around the AnTT proof checker (github.com/anthropics/rattle, folder antt/).

proofloop never decides anything itself: every verdict below is AnTT's exit status and its JSON report.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import time
from dataclasses import dataclass, field
from pathlib import Path


class AnttMissing(RuntimeError):
    pass


@dataclass
class Toolchain:
    antt: Path
    lib: Path
    native: Path
    rattle_commit: str | None = None

    @classmethod
    def find(cls) -> "Toolchain":
        """Locate antt and its standard library.

        $PROOFLOOP_ANTT_DIR points at an `antt/` folder of a rattle checkout that has been built with
        `cargo build --release -p antt -p antt-core`. Without it we look for `antt` on PATH and expect
        its library beside it, at ../../lib.
        """
        root = os.environ.get("PROOFLOOP_ANTT_DIR")
        if root:
            base = Path(root).expanduser().resolve()
            exe = base / "target" / "release" / "antt"
        else:
            found = shutil.which("antt")
            if not found:
                raise AnttMissing(
                    "antt not found: build it from github.com/anthropics/rattle "
                    "(cd antt && cargo build --release -p antt -p antt-core) and set "
                    "PROOFLOOP_ANTT_DIR to that antt/ folder"
                )
            exe = Path(found).resolve()
            base = exe.parent.parent.parent
        lib = base / "lib"
        if not exe.is_file():
            raise AnttMissing(f"no antt executable at {exe}")
        if not (lib / "antt-project.json").is_file():
            raise AnttMissing(f"no AnTT standard library at {lib}")
        commit = None
        head = base.parent / ".git"
        if head.exists():
            try:
                commit = subprocess.run(
                    ["git", "-C", str(base.parent), "rev-parse", "HEAD"],
                    capture_output=True, text=True, check=True,
                ).stdout.strip()
            except (subprocess.CalledProcessError, FileNotFoundError):
                commit = None
        return cls(antt=exe, lib=lib, native=lib / "native", rattle_commit=commit)

    @property
    def skill(self) -> Path:
        """The AnTT skill that ships with rattle (skills/antt/SKILL.md, Apache-2.0)."""
        return self.lib.parent.parent / "skills" / "antt" / "SKILL.md"


@dataclass
class Run:
    argv: list[str]
    exit: int
    stdout: str
    stderr: str
    seconds: float

    @property
    def text(self) -> str:
        """What a person (or a model) should read: the checker's lines, minus its cache notice."""
        lines = [
            ln for ln in (self.stdout + self.stderr).splitlines()
            if not ln.startswith("antt: cache:")
        ]
        return "\n".join(lines).strip()


@dataclass
class Report:
    verdict: str
    exit: int
    axioms: list = field(default_factory=list)
    trust: dict | list | None = None
    kernel_build: str | None = None
    raw: dict | None = None


def _run(argv: list[str], cwd: Path, timeout: int) -> Run:
    env = dict(os.environ, TERM="dumb")
    start = time.monotonic()
    try:
        proc = subprocess.run(argv, cwd=cwd, capture_output=True, text=True, timeout=timeout, env=env)
        code, out, err = proc.returncode, proc.stdout, proc.stderr
    except subprocess.TimeoutExpired as exc:
        code = 124
        out = exc.stdout.decode() if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err = (exc.stderr.decode() if isinstance(exc.stderr, bytes) else (exc.stderr or "")) + (
            f"\nproofloop: antt did not finish within {timeout} s"
        )
    return Run(argv=argv, exit=code, stdout=out, stderr=err, seconds=time.monotonic() - start)


class Checker:
    def __init__(self, tools: Toolchain, timeout: int = 300):
        self.tools = tools
        self.timeout = timeout

    def check(self, workspace: Path, allow_holes: bool = False) -> Run:
        argv = [str(self.tools.antt), "check", "--no-cache"]
        if allow_holes:
            argv += ["--allow-holes", "--goals"]
        argv.append("src")
        return _run(argv, workspace, self.timeout)

    def report(self, workspace: Path) -> Report:
        run = _run([str(self.tools.antt), "report", "--no-cache", "src"], workspace, self.timeout)
        start = run.stdout.find("{")
        if start < 0:
            return Report(verdict="no-report", exit=run.exit)
        data = json.loads(run.stdout[start:])
        verdicts = {lib.get("verdict") for lib in data.get("libraries", []) if lib.get("verdict")}
        verdict = data.get("verdict") or (verdicts.pop() if len(verdicts) == 1 else ",".join(sorted(verdicts)))
        return Report(
            verdict=verdict or "unknown",
            exit=data.get("exit_status", run.exit),
            axioms=data.get("axioms", []) or [],
            trust=data.get("trust"),
            kernel_build=(data.get("antt") or {}).get("kernel_build"),
            raw=data,
        )

    def recheck_slow(self, workspace: Path, name: str = "challenge.verdict") -> Run:
        """Recheck with AnTT's slow kernel, the one whose rules were verified with Aeneas.

        `antt check` writes the core terms to a fresh cache; `antt-core` rechecks them without the
        elaborator and prints the statement. Linux only: antt finds its build id through /proc.
        """
        import tempfile

        core = self.tools.antt.parent / "antt-core"
        with tempfile.TemporaryDirectory(prefix="proofloop-core-") as cache:
            env_cache = dict(os.environ, ANTT_CACHE_DIR=cache, TERM="dumb")
            first = subprocess.run([str(self.tools.antt), "check", "src"], cwd=workspace, env=env_cache,
                                   capture_output=True, text=True, timeout=self.timeout)
            if first.returncode != 0:
                return Run(["antt", "check", "src"], first.returncode, first.stdout, first.stderr, 0.0)
            return _run([str(core), "--kernel", "proved", "--allow-native-ext", "nat", "--show", name, cache],
                        workspace, self.timeout)

    def statement(self, workspace: Path, name: str) -> str:
        """The elaborated statement, printed standalone: everything a reader must trust, nothing else."""
        run = _run(
            [str(self.tools.antt), "print", "--standalone", "src/Spec.antt", name],
            workspace, self.timeout,
        )
        return "\n".join(ln for ln in run.stdout.splitlines() if not ln.startswith("src/Spec.antt: note"))
