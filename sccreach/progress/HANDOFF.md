# Handoff (after X19, 2026-10-14)
**State.** Done: R00-X19 (70 rounds). Last: X19 Incremental batch repair (E28), cost, offline reference.
Repaired do_inc_batch_reach_scc (E28): stale edgescomp pre-merge loop removed, every cross edge goes through find, redundant cubic reach[z] union dropped (repo sccreach.py); 117440-instance differential check 0 failures (evidence/X19)

**User instruction.** Minimal paper changes; `source/implementation/sccreach.py` is ground truth for intent
(AGENTS.md, Fidelity policy). On 2026-10-13 the user asked to run all rounds in sequence.

**Next round: none.** Read its card in `ROUND_PLAN.json` (title: -).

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
