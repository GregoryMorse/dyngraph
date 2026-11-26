# Rules for agents working in `dom/`

These rules add to the repository-level `AGENTS.md`, which still applies in full (resource limits,
servers, toolchain, 10,000-line Lean cap, no `sorry`/axioms/`native_decide`).

- Dominator source/proof work belongs in `dom/`; manuscript-only assets belong in Git-ignored
  `dom_paper/`. `dominators.py`, `graph.py` and `lnf/` are shared read-only input unless the user
  explicitly authorizes a scoped cross-project task (such as the 2026-11-11 relocation).
- `README.md` separates the SGL formalization from the open decremental research. Historical
  receipts retain original hashes/paths; follow `../tools/layout/organization_20261111.json`
  and `verify/relocation/RELOCATION_20261111.json`, not a silent rebase.
- Lean files use the module header (`module`, `public import`, `public section`, `@[expose]`).  `dom`
  must not import `LNF`; LNF imports `dom` through a bridge.
- Build locally one job at a time through the guarded runner, from `dom/formal`:
  `python ../../lnf/formal/tools/memory_exec.py --stats .lake/dom_memory.json -- lake build`.
- `python -I tools/check.py` (module header, line cap, forbidden tokens) must pass before a round is done.
- Commit locally only when asked; never push.
- Plan and round table: `PLAN.md`.  Claims ledger: `claims.json`.  Keep `ERRATA.md` for any correction
  an algorithm needs.
