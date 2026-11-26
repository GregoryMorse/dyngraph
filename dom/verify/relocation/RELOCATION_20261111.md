# Dominator/LNF separation — 2026-11-11

The user requested separation and a local commit of both research projects.
This is a layout/provenance change, not a new complexity result or Lean audit.

## Moved and preserved

- 166 standalone research files moved from `lnf/` to `dom/`.
- Two public raw benchmark CSVs moved to `dom/data/`.
- 32 private paper/build/dissertation files moved to ignored `dom_paper/`.
- All 200 sources/destinations and before/after SHA-256 hashes are listed in
  `RELOCATION_20261111.json`. No collision or overwrite was permitted.
- Existing Dom formalization sources and LNF sources were not edited: 2,440
  protected source files retain their input bytes. LNF's current proof-work
  changes were already present and are committed as a research snapshot,
  not newly proof-verified by this task.

Shared `dominators.py`, graph libraries, LNF-fused code, LNF-specific Lean
dominance/bridge lemmas and shared workload/artifact helpers intentionally
stay at their existing locations. They are not duplicate standalone DOM work.
Existing `PLAN.md`/`claims.json` describe SGL formalization; `DOM_*` notes
and `RESEARCH_LOG_dom.md` describe the separate open decremental programme.

## Mechanical adaptations and receipts

48 Python files and two active Markdown documents needed path/import edits.
No algorithm, theorem statement or Lean source was changed. Paper sources,
all old result JSONs, chronological logs and archived plans retain literal
historical bytes. Active entry points and artifact/data paths now use the new
layout; old commands printed in historical records remain historical.

`history/relocation_20261111_sources.zip` preserves every changed Python
preimage, indexed and SHA-pinned in the relocation record. The ZIP contains
Python sources only. `dom_layout.py` accepts a historical source receipt only
if its preserved original bytes AND the exact migrated live bytes match the
record. It does not accept arbitrary later edits or re-label old verification.
New result manifests still hash the actual current source bytes.

`tools/migrate_layout.py --verify` checks this dated relocation snapshot.
Later legitimate research edits can invalidate its byte-equality check;
they need new evidence, not a silent alteration of this dated receipt.
The manuscripts and dissertation patch are intentionally NOT committed.

## Checks actually executed

The required memory runner serialized all checks, with peak committed memory
235,294,720 bytes and peak observed aggregate working set 256,618,496 bytes.
`RELOCATION_CHECK_20261111.json` retains commands, outputs, hashes and scope.

- Parsed all 65 moved Python files; imported six benchmark/research modules.
- Checked 497 historical source hashes across 32 unchanged manifests using
  explicit relocation provenance.
- Validated all 103 artifact inventory/sample members and the manuscript-free
  manifest boundary, without rebuilding or replacing a released artifact.
- Existing Dom source hygiene: 47 Lean files, zero problems. No Lean compile.
- Existing paper/artifact guard: 53 core labels, 324 environment events,
  eleven citations, unchanged counters and no general-bound certification.
- Publication-boundary unit tests: 12 passed, including the new DOM paths.
- Native policy/certificate regression: 33 focused rows plus five arbitrary
  words; 1,549 identical checked prefixes and 51,200 independent tree queries.
  The complete fresh result is `relocation_evidence/gate_results_20261111.json`.
- Final relocation recheck confirms unchanged historical inputs/protected bytes.
- Staged publication check finds no private-paper or cache paths. All 71 Lean
  files in the research snapshot are below the 10,000-line cap (largest: 6,286).
  Git's whitespace check passes with CRLF recognized as a line ending; no
  source normalization was used to obtain that result.

This is NOT current Lean kernel/axiom verification. Existing proof receipts
and theorem statuses remain as they were. Neither general decremental
linear-space headline is asserted by the relocation.

All private paper paths and formal build caches remain ignored. Unrelated
enumeration work is excluded from the commit; only the necessary shared
publication-guard scope/test updates are included. No push, server retrieval,
server resumption, background watcher or proof job was performed.
