"""The proposer: Claude, through the Claude Code CLI in headless mode.

The model gets read-only tools (Read, Grep, Glob) so it can look things up in AnTT's standard library,
and no hooks, MCP servers, slash commands or settings from the machine it runs on.
It cannot run the checker, write files or change the spec: it answers with the full text of
`Solution.antt`, and the loop decides what happens to it.
"""

from __future__ import annotations

import json
import os
import re
import shlex
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path

from .antt import Toolchain
from .workspace import Challenge

SYSTEM = """\
You write AnTT: definitions and proofs that a proof kernel checks. You are one half of a loop.
You propose the full text of one file, `src/Solution.antt`. The other half is the AnTT checker,
whose output you will see on the next round. Nothing you say is believed; only what the kernel accepts.

Rules
- Answer with exactly one fenced block ```antt ... ``` holding the whole of `src/Solution.antt`,
  then at most five lines of plain text on what you changed and why.
- The library is called `challenge`. Import the spec with `from challenge.Spec use ...`.
  Import the standard library as the skill shows (`std.*`, `native.*`, `Prim.Native.Nat`).
- Never declare an axiom or a postulate, never redefine the spec, never add a module.
  The spec, the harness (`src/Lib.antt`) and the project file are frozen; a solution that touches
  them, or that the kernel accepts only with an axiom or a hole, is rejected.
- While you explore, you may leave named holes (`?name`): the checker then prints the goal of
  each one, with its context. The final answer must have none.
- You may read AnTT's standard library with your tools ({lib}) to find names and their types.
  Never guess a lemma's name: look it up, or state and prove the lemma yourself.
- If the statement is a `Claim` and it is false, do not try to prove it: define
  `pub refutation : Claim → ⊥` instead of `pub proof : Claim`. A refutation is checked too.

The AnTT skill (from github.com/anthropics/rattle, Apache-2.0) follows.

{skill}
"""

FIRST = """\
Challenge: {title}
{summary}

The frozen spec, `src/Spec.antt`:

```antt
{spec}
```

The frozen harness, `src/Lib.antt` (what the kernel checks your file against):

```antt
{lib}
```
{alt}
Write `src/Solution.antt`. Start from this stub:

```antt
{stub}
```
"""

AGAIN = """\
Round {round}. Your last `src/Solution.antt`:

```antt
{last}
```

The checker said (`antt check --allow-holes --goals src`, exit {exit}):

```text
{output}
```

{nudge}Answer with the whole corrected file.
"""


@dataclass
class Proposal:
    text: str
    solution: str | None
    seconds: float
    cost_usd: float | None
    tokens_in: int | None
    tokens_out: int | None
    raw_exit: int


def extract(text: str) -> str | None:
    blocks = re.findall(r"```antt[^\n]*\n(.*?)```", text, re.S)
    return blocks[-1].strip() + "\n" if blocks else None


def _clip(text: str, limit: int = 14000) -> str:
    if len(text) <= limit:
        return text
    head = text[: limit // 2]
    tail = text[-limit // 2 :]
    return f"{head}\n… ({len(text) - limit} characters cut) …\n{tail}"


class Claude:
    """Calls `claude -p`. $PROOFLOOP_CLAUDE overrides the command (for example a wrapper script)."""

    def __init__(self, tools: Toolchain, model: str, effort: str | None, timeout: int = 1800):
        self.tools = tools
        self.model = model
        self.effort = effort
        self.timeout = timeout
        self.command = shlex.split(os.environ.get("PROOFLOOP_CLAUDE", "claude"))
        skill = tools.skill.read_text() if tools.skill.is_file() else "(skill file not found)"
        self.system = SYSTEM.format(skill=skill, lib=tools.lib)

    def ask(self, prompt: str, cwd: Path) -> Proposal:
        argv = self.command + [
            "-p",
            "--output-format", "json",
            "--model", self.model,
            "--tools", "Read,Grep,Glob",
            "--add-dir", str(self.tools.lib),
            "--strict-mcp-config",
            "--setting-sources", "",
            "--disable-slash-commands",
            "--no-session-persistence",
            "--system-prompt", self.system,
        ]
        if self.effort:
            argv += ["--effort", self.effort]
        start = time.monotonic()
        proc = subprocess.run(
            argv, input=prompt, capture_output=True, text=True, cwd=cwd, timeout=self.timeout,
        )
        seconds = time.monotonic() - start
        text, cost, tin, tout = proc.stdout, None, None, None
        try:
            data = json.loads(proc.stdout)
            text = data.get("result") or ""
            cost = data.get("total_cost_usd")
            usage = data.get("usage") or {}
            tin = sum(int(usage.get(k) or 0) for k in (
                "input_tokens", "cache_read_input_tokens", "cache_creation_input_tokens"))
            tout = usage.get("output_tokens")
        except (json.JSONDecodeError, TypeError):
            text = proc.stdout + proc.stderr
        return Proposal(
            text=text, solution=extract(text), seconds=seconds, cost_usd=cost,
            tokens_in=tin, tokens_out=tout, raw_exit=proc.returncode,
        )

    @staticmethod
    def first_prompt(ch: Challenge, lib: str, stub: str) -> str:
        alt = ""
        if ch.kind == "claim":
            from .workspace import LIB_REFUTED
            alt = ("\nIf your file defines `pub refutation` instead of `pub proof`, the harness is this one:\n\n"
                   f"```antt\n{LIB_REFUTED.strip()}\n```\n")
        return FIRST.format(title=ch.title, summary=ch.summary, spec=ch.spec.strip(), lib=lib.strip(),
                            stub=stub.strip(), alt=alt)

    @staticmethod
    def again_prompt(round_no: int, last: str, exit_code: int, output: str, nudge: str = "") -> str:
        return AGAIN.format(round=round_no, last=last.strip(), exit=exit_code, output=_clip(output),
                            nudge=nudge)
