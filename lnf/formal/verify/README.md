# LNF verification material

This directory separates verification support from the Lean project's public
module tree. No Lean file was moved, edited or omitted in the reorganization.

- `check.py`, `inventory.py`, `scope.py`, `audit_layout.py`, `source_*.py`
  and Python tests: admission, source-binding, inventory and evidence tools.
- `reports/`: original JSON/TXT reports, bindings, inventories and receipts.
- `reviews/`: supporting reviews and archived plans, with their original text.
- `evidence/`: the former `formal/evidence/` payload.
- `history/`: former history/progress files and preserved old Python caches.

`../LNF/`, `../LNF.lean`, `../lakefile.lean`, `../lean-toolchain`, claim and
round controls remain at the Lean project root. `../tools/` holds operational
build/registration tools; the existing guarded runner path is unchanged.
`../witnesses/` remains where it was because it includes archived Lean modules
and frozen input snapshots. Paused `server_grind/` and STOP markers are untouched.

From `lnf/formal`, the current checker/inventory entry points are:

```text
python tools/memory_exec.py -- python verify/check.py
python tools/memory_exec.py -- python verify/inventory.py --check
python tools/memory_exec.py -- python tools/verify_serial.py
```

These are verification commands, not an instruction to resume paused work.
The reorganization ran no Lean compile or remote job. Baseline controls already
had an audit-root-count mismatch and source-binding mismatches; they are NOT
repaired, hidden, regenerated or downgraded by this layout change.

`lnf_formal_layout.py` keeps the Lean project root fixed. It uses the explicit
map in `tools/layout/organization_20261111.json` for moved report/tool paths.
Historical JSON identifiers, source pins and receipt bytes remain unchanged.
The Python filesystem API is not monkey-patched, and the source/axiom/root
policies are not relaxed. Modified path-plumbing preimages are archived in
`tools/layout/history/organization_20261111_preimages.zip`.

The moved-path map and evidence are repository-relative; see
`tools/RESEARCH_ORGANIZATION_20261111.md` for the no-deletion inventory and
the exact before/after check results.
