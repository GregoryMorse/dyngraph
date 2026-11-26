# LNF and DOM verification organization — 2026-11-11

Requested scope: organize by moving; do not delete anything. No payload file,
receipt, original source version, old cache or empty audit directory was discarded.
No Lean module was moved or edited. No research/proof status was changed.

## Current layout

```text
lnf/
  audit/                 former top-level lnf_audit, including logs and samples
  formal/
    LNF/                 unchanged Lean module paths
    tools/               guarded runner and operational proof tools, stable entry points
    verify/
      *.py               checker, inventory and source-binding modules
      reports/           original JSON/TXT evidence and receipts
      reviews/           original supporting reviews and archived plans
      evidence/          previous evidence payload
      history/           previous histories/progress and preserved caches
    witnesses/           unchanged archived inputs, including Lean modules
    server_grind/        unchanged, still paused
dom/
  formal/                unchanged SGL Lean project
  verify/
    *.py, *.json         experiments, benchmarks, probes and matching results
    tree_research/       former tools/tree_research
    relocation/          original relocation records, dated scripts and evidence
    history/             original preimage archive and preserved caches
  tools/                 source hygiene and paper-table/text generators
  data/                  public raw benchmark CSVs
dom_paper/               unchanged, private and Git-ignored
```

Core Lake files, claims/round controls and current navigation documents remain
at their project roots. `lnf/formal` drops from 1,228 root files to 19.
The original paused-server files/markers and guarded runner were not moved.
Directories containing archived Lean modules stay in place to preserve module
identities. There is no new Lean header, axiom, declaration or import rewrite.

## Integrity and compatibility

`layout/organization_20261111.json` inventories 1,580 moved files, all exact
before/after hashes, directory moves, path/import/navigation adaptations and 1,979
protected Lean/core/server-state files. All protected bytes remain unchanged.
All historical JSON and moved report/review/log/cache payload bytes are unchanged.

Modified import/path plumbing has exact original preimages preserved in
`layout/history/organization_20261111_preimages.zip`. No old receipt hash is
rewritten. The explicit `research_layout.py` map resolves historical names for
verification tools without monkey-patching Python's filesystem APIs. New report
joins go to the verification directories rather than recreating root clutter.

The guarded runner remains `lnf/formal/tools/memory_exec.py`. Serialized Lean
verification still checks the same admission/root/axiom/cap policies, but future
reports identify the path-adjusted checker honestly rather than claiming its
bytes are unchanged. Remote adapter pins require the exact archived preimage
AND current recorded relocated bytes; arbitrary edits are not accepted. Its
pre-existing stale audit-parser pin is not waived. No remote job was started.

Historical commands/identifiers inside frozen reports and logs remain literal.
Use the current READMEs for commands. Previous relocation scripts/receipts now
under `dom/verify/relocation/` describe their old snapshot, not this new layout.

## What was actually checked

Raw before/after outputs and memory receipts are retained in
`layout/checks/20261111/`; nothing from this task is cleaned away.

- All moved payloads, original preimages and protected files pass hash checks.
- Python syntax/import controls and all three artifact-builder inventories pass.
- 497 historical DOM source hashes across 32 manifests retain explicit provenance.
- The full focused native regression passes 33 families, 1,230 checked prefixes
  and 51,200 independent marker queries, with zero live-oracle calls.
- Generated source-binding bytes are identical to their computed pre-move bytes.
- Passing pre-move controls still pass; pre-existing failures remain the SAME
  failures, not new exceptions hidden behind a common nonzero exit status.
- The remote frozen-pin pass/fail profile is preserved without executing a
  remote adapter or compiling Lean.

Three pre-move failing command controls remain intentionally unfixed:

1. `test_audit_layout.py` expects 12,340 roots, while its current input has 12,784.
2. `source_dfs_d3_binding.py --check` reports a provenance/manifest mismatch.
3. `source_caller_graph_rows_binding.py --check` reaches the existing
   `DFS_ADOPTION_SOURCE_BINDING.json` mismatch.

The additional computed-child control still reports its pre-existing
`DFS_STORAGE_SOURCE_BINDING.json` mismatch. No test constant or frozen binding
was regenerated to make these pass. The layout result is **no new failures**,
not a claim that the LNF proof pipeline is green or either paper complete.

No deletion, artifact rebuild/replacement, checkpoint fetch, server resumption,
background watcher or Lean proof job was performed. This is a source-layout
change only; publication and mathematical verification conclusions are unchanged.
