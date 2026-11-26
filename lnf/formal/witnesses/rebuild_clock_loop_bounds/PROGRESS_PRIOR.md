# Current proof state — 2026-10-13

Goal active/incomplete; R01 turn142; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.

Closed: Three roots preserve strict interval timestamp ceilings through actual owned native iterator advancement, fresh child descent and complete scans. Native private11 cursor ownership and intervalList ownership exclude aliasing directly. Iterator advances and child scans retain their input clock; exhausted scans write the current post clock and advance the ceiling to the actual finalTime.

Exact domain: Finite SourceRebuildNextRun, SourceRebuildDescendRun and SourceRebuildScanRun on maintained backend storage, with BEFORE strict timestamp bounds, actual private stack ownership and successor attribute. Native cursor ownership is required only when order=None. All resulting bounds follow from executed mutations; no desired AFTER bounds, SourceOuterMemory or Jungle premise.

Acceptance met for strict payload bounds through owned iterator, descent and actual scan transitions. Focused Lean4.35.0-rc3 passed the changed target; all attempt logs/SHA retained. Three roots/versioned binding registered for trusted capture/controller audit. No whole-scope promotion.

Controller boundary ea8a64fc5b31 verified 1286 sources/9449 roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.

Residual and exact next lemma/tactic: Next sourceRebuildWhile_clockEntryBounds: derive each active cursor owner from actual pending stack tuple reads and existing prepared-active/frontier lemmas, preserve strict ceilings through pop, prepare and the new scan result, then recurse on actual nextTime. Bind the seed and caller ceiling; derive parent_pre strictness and event uniqueness. Jungle interval_valid, pre/post injectivity, laminarity, distinct events and ancestry_intervals remain open, as do sorted traversal, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates.
