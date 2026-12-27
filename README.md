# proofloop

**Claude writes the code and the proof. A proof kernel decides. You only read the spec.**

[![proofs](https://github.com/vpetreski/proofloop/actions/workflows/proofs.yml/badge.svg)](https://github.com/vpetreski/proofloop/actions/workflows/proofs.yml)
· [the receipts](https://vpetreski.github.io/proofloop/) · [the article](https://vanja.io/anthropic-rattle/)

When a model writes most of the code, reading all of it stops scaling. proofloop tries the other bargain:
a person writes and reviews a short **spec**, Claude writes the **implementation and its proof**, and
[AnTT](https://github.com/anthropics/rattle/tree/main/antt), the proof checker under Anthropic's
[Rattle](https://github.com/anthropics/rattle) language, decides whether they are right. Nothing the model
says is believed. Only what the kernel accepts.

```
            ┌──────────── errors and open goals, verbatim ────────────┐
            ▼                                                          │
   spec ─▶ Claude ─▶ src/Solution.antt ─▶ antt check (sealed copy) ─▶ accepted? ─▶ gate ─▶ receipt
  (read by    (writes code     (the only file the                         │
   a person)   and proof)       model controls)                           └─ no: next round
```

## The receipts

| Challenge | What had to be proved | Opus 5.5 | Sonnet 5.5 | Haiku 5.5 |
|---|---|---|---|---|
| [`stack-compiler`](challenges/stack-compiler/Spec.antt) | a compiler from arithmetic with variables to a stack machine leaves exactly the interpreter's answer on any stack, in any environment | proved · 1 | proved · 1 | proved · 1 |
| [`run-length`](challenges/run-length/Spec.antt) | run-length encoding is lossless **and** canonical | proved · 1 | proved · 1 | proved · 1 |
| [`insertion-sort`](challenges/insertion-sort/Spec.antt) | a sort's output is ascending and keeps every value's count | proved · 1 | proved · 1 | proved · 1 |
| [`type-safety`](challenges/type-safety/Spec.antt) | a type checker accepts exactly the well-typed programs, and every accepted program evaluates to a value of its type | proved · 1 | proved · 1 | proved · 2 |
| [`regex`](challenges/regex/Spec.antt) | a regex matcher agrees with the textbook rules for alternation, sequence and star, both ways | proved · 1 | proved · 1 | proved · 3 |
| [`avl`](challenges/avl/Spec.antt) | AVL insertion keeps the keys ascending, every node balanced with a correct cached height, and adds exactly the new key | proved · 2 | proved · 1 | proved · 12 |
| [`midpoint`](challenges/midpoint/Spec.antt) | `lo + (hi - lo) / 2 ≡ (lo + hi) / 2` for all naturals | **refuted** · 1 | **refuted** · 1 | **refuted** · 1 |

Each cell: the outcome, then the rounds until the gate passed. Effort `high`, through `claude -p` with read-only
tools, on 2026-12-18 and 19. [`proofs/`](proofs/) holds the Opus `Solution.antt` files with their receipts,
[`runs/`](runs/) every Opus round (what Claude wrote, and what the kernel said back), and
[`bench/`](bench/) the same for Sonnet and Haiku, with [`bench/summary.json`](bench/summary.json): wall time,
tokens and Claude Code's API-equivalent cost estimate per run. CI re-judges every committed proof, all
three models', from scratch on each push, with AnTT's fast kernel and again with its slow one, and fails if a
receipt names another spec, solution, statement or outcome than the files beside it.

The rounds are where the loop earns its name. Opus's first AVL answer was 389 lines and the kernel checked
none of them: line 229 used `as`, a reserved word, as a variable name. The parse error went back verbatim,
Claude renamed it in two places and changed nothing else, and all 48 declarations were accepted. Haiku's
first regex answer invented lemma names the library does not have; the kernel's scope errors said so, and
round 3 was clean. Haiku's AVL tree took all twelve rounds the loop allows, about 40 minutes: the open goals
went from four to two to one, and the twelfth submission, 377 lines, was accepted.

## The idea in one file

A challenge is one AnTT file. It defines what the program must mean and ends in a record type, the
**contract**. For the compiler:

```antt
pub record Contract : Type 0 where
  pub compile : Expr → List Instr
  pub correct : (env : ℕ → ℕ) (e : Expr) (s : List ℕ) → exec env (compile e) s ≡ eval env e ∷ s
```

Claude's whole job is to produce a value of that type: a function and a proof about it. proofloop
writes the harness that asks the kernel exactly that question, and the model never touches it:

```antt
verdict : Contract
verdict = solution
```

This is the shape of Rattle's own design, in miniature. Rattle turns each function's `requires` and
`ensures` into a record of proof obligations, and "proving a function is like filling in a struct" (its
guide). Its threat model aims at trusting a program "without reading its proofs, even if their author is
careless or looking for a shortcut". A model under pressure to pass is exactly that author.

## The gate

A model that wants a green check has cheap ways out. Each one is closed by a check that never reads the
proof:

| Way out | What stops it | Test |
|---|---|---|
| Assume the result (`axiom magic : Contract`) | `antt report` must say exactly `accepted`, and no axiom may be reached | `cheat-axiom.antt` |
| Leave the hard part open (`?later`) | the final check runs without `--allow-holes` | `cheat-hole.antt` |
| Prove an easier contract with the same name | the frozen harness imports `Contract` from the spec, so the types do not match | `cheat-shadow.antt` |
| "Prove" by endless recursion | AnTT accepts only structural recursion | `cheat-loop.antt` |
| Refute a claim without a counterexample | the negation is checked like any proof | `midpoint-bluff.antt` |
| Edit the spec, harness or project file | they are rewritten from the challenge before each check and hashed after | every run |

The model also never runs the checker or writes a file: it gets read-only tools (Read, Grep, Glob) over
AnTT's standard library, and answers with the text of `Solution.antt`. proofloop does the rest.

## The spec is the product

The kernel proves what you asked, not what you meant. The run-length spec has two clauses:

```antt
pub lossless : (xs : List ℕ) → decode (encode xs) ≡ xs
pub canonical : (xs : List ℕ) → Canonical (encode xs)
```

Drop `canonical` and the spec still reads well. It also accepts an encoder that emits one run per
element, which is lossless and compresses nothing; [the test suite proves it](tests/test_gate.py)
(`test_weak_spec_accepts_a_useless_encoder`). That is the job that is left for a person: not reading 57
lines of proof, but noticing that a 20-line spec forgot to say "and it must actually compress".

## Start here

You need a Rust toolchain, a C compiler and Python 3.11+. AnTT builds in about 15 minutes; on an M4 Max it
took 7 (Anthropic has only tested it extensively on x86-64 Linux; it built and ran on macOS arm64 for
these runs).

```sh
git clone https://github.com/anthropics/rattle ~/src/rattle
(cd ~/src/rattle/antt && cargo build --release -p antt -p antt-core)
export PROOFLOOP_ANTT_DIR=~/src/rattle/antt

git clone https://github.com/vpetreski/proofloop && cd proofloop
python3 -m venv .venv && . .venv/bin/activate && pip install -e .
proofloop doctor              # finds antt, its library and the AnTT skill
proofloop verify              # re-judges every committed proof, no model involved
python -m unittest discover -s tests   # the gate refuses every cheat in tests/fixtures
proofloop run midpoint        # needs Claude Code (`claude`) signed in
```

`proofloop run CHALLENGE --model claude-opus-5-6 --effort high --rounds 12` runs the loop; `proofloop
site` renders [the receipts](https://vpetreski.github.io/proofloop/) into `docs/`. `$PROOFLOOP_CLAUDE`
replaces the `claude` command, for example with a wrapper that picks an account.

### Write your own challenge

Make `challenges/NAME/` with a `challenge.json` (`title`, `kind`, `summary`) and a `Spec.antt` that ends in
either `pub record Contract` (the model writes code and proof) or `abbrev pub Claim : Type 0` (the model
proves it or proves its negation). Mark the record's fields `pub`. Check that the spec elaborates, then
`proofloop run NAME`. Spend your review time on the spec: it is the only file whose meaning is not checked.

## What you trust

- **AnTT's kernel, elaborator and native `nat` extension**, at the rattle commit pinned in
  [CI](.github/workflows/proofs.yml). AnTT is a research preview, not security audited, with
  [known holes](https://github.com/anthropics/rattle/blob/main/antt/docs/soundness-record.md); do not use
  it, or this, for anything that matters yet.
- **The gate**: about 280 lines of Python in [`gate.py`](src/proofloop/gate.py) and
  [`workspace.py`](src/proofloop/workspace.py), and the frozen harness in the latter.
- **The spec**, which only a person can check against what they meant.
- On macOS, `antt` finds no `/proc` and runs with no cache at all, so nothing is taken from a previous run;
  proofloop passes `--no-cache` everywhere anyway. In CI, on Linux, `proofloop verify --slow-kernel` also
  rechecks the core terms with `antt-core --kernel proved`, the second kernel whose rules Anthropic proved
  with Aeneas (that proof is not published).

You do **not** trust Claude, its explanations, or the 892 lines of proof in `proofs/`.

A way past the gate is a security problem: [SECURITY.md](SECURITY.md) says how to report one privately.

## Why AnTT and not Rattle itself

Rattle's compiler needs x86-64 Linux, 32 GiB and a four-to-six-hour bootstrap. AnTT is the part that
decides: Rattle lifts every contract into AnTT proof obligations and AnTT checks them. proofloop uses the
decider directly, on functional programs written in AnTT, so the whole loop runs on a laptop in seconds a
round.

## License

Apache-2.0. proofloop is an independent project and is not affiliated with or endorsed by Anthropic; see
[NOTICE](NOTICE). Built by [Vanja Petreski](https://vanja.io), who builds AI systems that are checked
rather than trusted.
