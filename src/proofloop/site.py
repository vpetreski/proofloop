"""Render docs/: one receipt page per challenge and an index. Static HTML, no JavaScript, no build step."""

from __future__ import annotations

import html
import json
import re
from pathlib import Path

from .workspace import CHALLENGES, PROOFS, ROOT, Challenge

DOCS = ROOT / "docs"
REPO = "https://github.com/vpetreski/proofloop"

CSS = """
:root{--bg:#07080a;--panel:#0e1014;--line:#1d2129;--ink:#e8eaed;--dim:#8a909c;--ok:#3cff9e;--bad:#ff4d5e;
--warn:#ffb547;--acc:#7c5cff;--mono:"JetBrains Mono",ui-monospace,SFMono-Regular,Menlo,monospace;
--sans:"Space Grotesk",ui-sans-serif,system-ui,sans-serif}
*{box-sizing:border-box}html{background:var(--bg)}body{margin:0;color:var(--ink);font:16px/1.55 var(--sans)}
a{color:var(--ink);text-decoration-color:var(--acc);text-underline-offset:3px}
.wrap{max-width:1120px;margin:0 auto;padding:40px 24px 80px}
.top{display:flex;justify-content:space-between;align-items:center;font:13px var(--mono);color:var(--dim);
border-bottom:1px solid var(--line);padding-bottom:14px;margin-bottom:48px}
.top b{color:var(--ink);letter-spacing:.08em}
h1{font-size:clamp(40px,7vw,88px);line-height:.95;letter-spacing:-.03em;margin:0 0 20px;font-weight:700}
h1 em{font-style:normal;color:var(--ok)}
h2{font:600 13px var(--mono);letter-spacing:.14em;text-transform:uppercase;color:var(--dim);margin:56px 0 16px}
.lede{font-size:20px;color:#c5c9d1;max-width:760px}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(250px,1fr));gap:14px;margin-top:40px}
.card{display:block;background:var(--panel);border:1px solid var(--line);padding:20px;text-decoration:none;
transition:border-color .15s}.card:hover{border-color:var(--acc)}
.card h3{margin:10px 0 8px;font-size:19px;line-height:1.2}.card p{margin:0;color:var(--dim);font:13px var(--mono)}
.stamp{display:inline-block;font:700 12px var(--mono);letter-spacing:.16em;padding:4px 8px;border:2px solid}
.proved{color:var(--ok);border-color:var(--ok)}.refuted{color:var(--warn);border-color:var(--warn)}
.open{color:var(--dim);border-color:var(--line)}
.big{font:800 clamp(56px,11vw,140px)/.9 var(--mono);letter-spacing:-.04em;margin:8px 0 24px}
.big.proved{color:var(--ok);border:0}.big.refuted{color:var(--warn);border:0}
.facts{display:grid;grid-template-columns:repeat(auto-fit,minmax(160px,1fr));border:1px solid var(--line)}
.facts div{padding:16px 18px;border-right:1px solid var(--line)}.facts div:last-child{border-right:0}
.facts span{display:block;font:12px var(--mono);color:var(--dim);text-transform:uppercase;letter-spacing:.1em}
.facts b{font:600 24px var(--mono)}
pre{background:var(--panel);border:1px solid var(--line);padding:18px 20px;overflow:auto;font:13.5px/1.6 var(--mono);
margin:0}pre .c{color:#6b7280}pre .k{color:#c4b5fd}pre .t{color:#7dd3fc}
.rounds{display:flex;flex-direction:column;gap:6px}
.r{display:grid;grid-template-columns:70px 160px 1fr;gap:14px;align-items:center;background:var(--panel);
border-left:4px solid var(--bad);padding:10px 14px;font:13px var(--mono)}
.r.holes{border-left-color:var(--warn)}.r.ok{border-left-color:var(--ok)}.r .msg{color:var(--dim);overflow:hidden;
text-overflow:ellipsis;white-space:nowrap}
.gate{list-style:none;padding:0;margin:0;font:14px var(--mono)}.gate li{padding:8px 0;border-bottom:1px solid var(--line)}
.gate li:before{content:"✓  ";color:var(--ok);font-weight:700}
.hash{font:12px var(--mono);color:var(--dim);word-break:break-all}
details summary{cursor:pointer;font:13px var(--mono);color:var(--dim);margin-bottom:12px}
.foot{margin-top:72px;border-top:1px solid var(--line);padding-top:18px;font:13px var(--mono);color:var(--dim)}
.loop{display:grid;grid-template-columns:repeat(3,1fr);gap:0;border:1px solid var(--line);margin-top:36px}
.loop div{padding:22px;border-right:1px solid var(--line)}.loop div:last-child{border-right:0}
.loop b{display:block;font:700 13px var(--mono);letter-spacing:.12em;margin-bottom:8px}
table.bench{width:100%;border-collapse:collapse;font:14px var(--mono)}.bench th,.bench td{padding:10px 12px;
border-bottom:1px solid var(--line);text-align:left}.bench th{color:var(--dim);font-weight:600;font-size:12px;
letter-spacing:.1em;text-transform:uppercase}.okc{color:var(--ok)}.badc{color:var(--bad)}.dim{color:var(--dim)}
@media(max-width:700px){.r{grid-template-columns:50px 1fr}.r .msg{grid-column:1/-1}.loop{grid-template-columns:1fr}
.loop div{border-right:0;border-bottom:1px solid var(--line)}}
"""

HEAD = """<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>{title}</title>
<meta name="description" content="{desc}">
<link rel="preconnect" href="https://fonts.googleapis.com"><link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=JetBrains+Mono:wght@400;600;700;800&family=Space+Grotesk:wght@400;600;700&display=swap" rel="stylesheet">
<style>{css}</style></head><body><div class="wrap">
<div class="top"><a href="index.html" style="text-decoration:none"><b>PROOFLOOP</b></a><span>the model proposes · the kernel disposes</span><a href="{repo}">github</a></div>
"""

FOOT = """<div class="foot">Checked by AnTT, the proof checker of <a href="https://github.com/anthropics/rattle">Rattle</a>
(research preview, not security audited). proofloop trusts AnTT's kernel and its own gate; read
<a href="{repo}#what-you-trust">what you trust</a>. Code: <a href="{repo}">{repo}</a>.</div></div></body></html>"""

KEYWORDS = r"\b(from|use|pub|abbrev|data|record|where|unfolding|let|in|elim|mod|Type)\b"


def highlight(src: str) -> str:
    out = []
    for line in src.splitlines():
        esc = html.escape(line)
        if line.lstrip().startswith("--"):
            out.append(f'<span class="c">{esc}</span>')
            continue
        esc = re.sub(KEYWORDS, r'<span class="k">\1</span>', esc)
        esc = re.sub(r"\b(ℕ|List|Contract|Claim|Expr|Instr|Run|Unit)\b", r'<span class="t">\1</span>', esc)
        out.append(esc)
    return "\n".join(out)


def latest_run(name: str) -> Path | None:
    runs = sorted((ROOT / "runs" / name).glob("*/receipt.json"))
    return runs[-1].parent if runs else None


def first_error(run_dir: Path | None, n: int) -> str:
    if not run_dir:
        return ""
    f = run_dir / f"round-{n:02d}.kernel.txt"
    if not f.is_file():
        return ""
    for ln in f.read_text().splitlines():
        if re.match(r"src/Solution\.antt:\d+:\d+: \w+:", ln):
            return re.sub(r"^src/Solution\.antt:", "", ln)
    for ln in f.read_text().splitlines():
        if "goal ?" in ln:
            return ln.split(": ", 1)[-1]
    return ""


def fmt_tokens(n: int | None) -> str:
    if not n:
        return "–"
    return f"{n / 1000:.0f}k" if n >= 10000 else f"{n:,}"


def page(ch: Challenge, rec: dict | None) -> str:
    title = f"{ch.title} · proofloop"
    h = [HEAD.format(title=html.escape(title), desc=html.escape(ch.summary), css=CSS, repo=REPO)]
    state = rec["outcome"] if rec else "open"
    h.append(f'<span class="stamp {state}">{state.upper()}</span>')
    h.append(f"<h1>{html.escape(ch.title)}</h1><p class='lede'>{html.escape(ch.summary)}</p>")
    if rec:
        word = "PROVED" if state == "proved" else "REFUTED"
        h.append(f'<div class="big {state}">{word}</div>')
        h.append('<div class="facts">'
                 f'<div><span>rounds</span><b>{rec["round_count"]}</b></div>'
                 f'<div><span>wall time</span><b>{rec["wall_seconds"] / 60:.1f} min</b></div>'
                 f'<div><span>tokens in / out</span><b>{fmt_tokens(rec["tokens_in"])} / {fmt_tokens(rec["tokens_out"])}</b></div>'
                 f'<div><span>kernel</span><b>{html.escape(rec["kernel_verdict"])}</b></div></div>')
    h.append("<h2>The spec · the only file a person reads</h2>")
    h.append(f"<pre>{highlight(ch.spec)}</pre>")
    if rec:
        run_dir = latest_run(ch.name)
        h.append("<h2>The loop · every round the kernel judged</h2><div class='rounds'>")
        for r in rec["rounds"]:
            cls = "ok" if r["status"] == "accepted" else ("holes" if "hole" in r["status"] else "")
            msg = first_error(run_dir, r["round"]) if cls != "ok" else "accepted, then sealed and judged by the gate"
            h.append(f"<div class='r {cls}'><b>#{r['round']:02d}</b><span>{html.escape(r['status'])}</span>"
                     f"<span class='msg'>{html.escape(msg)}</span></div>")
        h.append("</div><h2>The gate · what had to hold</h2><ul class='gate'>")
        for c in rec["gate"]:
            h.append(f"<li>{html.escape(c['name'])}</li>")
        h.append("</ul><h2>The receipt</h2>")
        for k in ("spec_sha256", "statement_sha256", "solution_sha256", "rattle_commit", "kernel_build"):
            h.append(f"<p class='hash'>{k}: {html.escape(str(rec.get(k)))}</p>")
        h.append(f"<p class='hash'>model: {html.escape(rec['model'])} · effort {html.escape(str(rec['effort']))} · "
                 f"checked {html.escape(rec['checked_at'])}</p>")
        sol = PROOFS / ch.name / "Solution.antt"
        if sol.is_file():
            lines = len(sol.read_text().splitlines())
            h.append(f"<h2>The proof · {lines} lines you do not have to read</h2>")
            h.append("<details><summary>show the code and the proof Claude wrote</summary>"
                     f"<pre>{highlight(sol.read_text())}</pre></details>")
    h.append(FOOT.format(repo=REPO))
    return "".join(h)


def index(items: list[tuple[Challenge, dict | None]]) -> str:
    h = [HEAD.format(title="proofloop · Claude writes the proof, a kernel decides",
                     desc="Claude writes the code and the proof. A proof kernel decides. You only read the spec.",
                     css=CSS, repo=REPO)]
    h.append("<h1>Don't read the code.<br><em>Read the spec.</em></h1>")
    h.append("<p class='lede'>Claude writes the program and its proof. AnTT, the proof checker behind Anthropic's "
             "Rattle, decides whether they are right. Nothing Claude says is believed; only what the kernel "
             "accepts. These are the receipts.</p>")
    h.append("<div class='loop'><div><b>01 · PROPOSE</b>Claude writes <code>Solution.antt</code>: code and proof, one "
             "file. It can read the standard library, never the checker's switches.</div><div><b>02 · JUDGE</b>"
             "<code>antt check</code> runs on a sealed copy. Errors and open goals go back to Claude, verbatim."
             "</div><div><b>03 · SEAL</b>No holes, no axioms, spec and harness unchanged, verdict exactly "
             "<code>accepted</code>. Then a receipt.</div></div>")
    h.append("<div class='grid'>")
    for ch, rec in items:
        state = rec["outcome"] if rec else "open"
        meta = (f"{rec['round_count']} round{'s' if rec['round_count'] != 1 else ''} · "
                f"{rec['wall_seconds'] / 60:.1f} min · {ch.kind}" if rec
                else f"not proved yet · {ch.kind}")
        h.append(f"<a class='card' href='{ch.name}.html'><span class='stamp {state}'>{state.upper()}</span>"
                 f"<h3>{html.escape(ch.title)}</h3><p>{meta}</p></a>")
    h.append("</div>")
    bench = bench_table()
    if bench:
        h.append(bench)
    h.append(FOOT.format(repo=REPO))
    return "".join(h)


def model_order(model: str) -> tuple:
    """Opus, then Sonnet, then Haiku, then anything else; within a line the newest version first."""
    lines = ("opus", "sonnet", "haiku")
    line = next((i for i, name in enumerate(lines) if f"-{name}-" in model), len(lines))
    return line, [-int(n) for n in re.findall(r"\d+", model)], model


def bench_table() -> str:
    from .cli import summarize

    data = summarize()
    models = list(data["models"])
    if len(models) < 2:
        return ""
    models.sort(key=model_order)
    h = ["<h2>Three models, same specs, same kernel · rounds until accepted</h2>",
         "<div style='overflow-x:auto'><table class='bench'><tr><th>challenge</th>"]
    h += [f"<th>{html.escape(m.replace('claude-', ''))}</th>" for m in models]
    h.append("</tr>")
    for name in data["challenges"]:
        h.append(f"<tr><td><a href='{name}.html'>{name}</a></td>")
        for m in models:
            r = data["models"][m].get(name)
            if not r:
                h.append("<td class='dim'>–</td>")
                continue
            ok = r["outcome"] in ("proved", "refuted")
            cls = "okc" if ok else "badc"
            label = f"{r['rounds']} · {(r['wall_seconds'] or 0) / 60:.1f} min" if ok else f"gave up after {r['rounds']}"
            h.append(f"<td class='{cls}'>{html.escape(label)}</td>")
        h.append("</tr>")
    h.append("</table></div><p class='hash'>Each cell: rounds until the gate passed · wall time. Effort high, "
             "Claude Code headless, read-only tools. Raw rounds in runs/ and bench/.</p>")
    return "".join(h)


def build() -> Path:
    DOCS.mkdir(exist_ok=True)
    items = []
    for name in Challenge.names():
        ch = Challenge.load(name)
        rf = PROOFS / name / "receipt.json"
        rec = json.loads(rf.read_text()) if rf.is_file() else None
        items.append((ch, rec))
        (DOCS / f"{name}.html").write_text(page(ch, rec))
    (DOCS / "index.html").write_text(index(items))
    (DOCS / ".nojekyll").write_text("")
    return DOCS / "index.html"
