"""Close a round: python -I sccreach/tools/finish_round.py R09 "summary line 1" "line 2" ...

Sets the round to done, advances current_round to the first todo round whose dependencies are done,
appends a dated LOG entry and rewrites HANDOFF.md from a template.
"""
import datetime
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
rid, lines = sys.argv[1], sys.argv[2:]
plan = json.loads((ROOT / "ROUND_PLAN.json").read_text(encoding="utf-8"))
rounds = {r["id"]: r for r in plan["rounds"] + plan.get("optional_rounds", [])}
rounds[rid]["status"] = "done"
okay = lambda s: rounds[s]["status"] in ("done", "split")
nxt = next((r["id"] for r in plan["rounds"] + plan.get("optional_rounds", []) if r["status"] == "todo" and all(okay(d) for d in r.get("depends_on", []))), "none")
plan["current_round"] = nxt
(ROOT / "ROUND_PLAN.json").write_text(json.dumps(plan, indent=2, ensure_ascii=False), encoding="utf-8")
title = rounds[rid]["title"]
entry = [f"\n## {datetime.date.today().isoformat()}, {rid}: {title} (done)", ""] + [f"- {l}" for l in lines] + ["- Gate: SRC, LEDGER" + (", LEAN" if rounds[rid].get("evidence") == "lean" else "") + "."]
with open(ROOT / "progress/LOG.md", "a", encoding="utf-8") as f:
    f.write("\n".join(entry) + "\n")
done = [r["id"] for r in plan["rounds"] + plan.get("optional_rounds", []) if r["status"] == "done"]
handoff = f"""# Handoff (after {rid}, {datetime.date.today().isoformat()})
**State.** Done: {done[0]}-{done[-1]} ({len(done)} rounds). Last: {rid} {title}.
{lines[0] if lines else ''}

**User instruction.** Minimal paper changes; `source/implementation/sccreach.py` is ground truth for intent
(AGENTS.md, Fidelity policy). On 2026-10-13 the user asked to run all rounds in sequence.

**Next round: {nxt}.** Read its card in `ROUND_PLAN.json` (title: {rounds[nxt]['title'] if nxt != 'none' else '-'}).

**Resume commands** (repository root):
```
python -I sccreach/tools/source_manifest.py --verify
python -I sccreach/tools/plan_tool.py --check --render
cd sccreach/formal && python ../../lnf/formal/tools/memory_exec.py --stats ../evidence/<R>/mem.json -- lake build
python -I sccreach/formal/tools/check.py --axioms <build log>
```
Run lake from `sccreach/formal` (not the repo root). Run `render_errata.py --build` directly, never inside memory_exec.
Write scripts with the Write tool (heredocs lose backslashes). Never use .79/.80; no commits unless asked.

**Blockers:** none. **User decisions pending** (non-blocking before release): licence/repo name, optional X rounds,
consulting T. Kozsik, any external submission.
"""
(ROOT / "progress/HANDOFF.md").write_text(handoff, encoding="utf-8")
print("next:", nxt)
