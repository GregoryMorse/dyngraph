# Current proof state — 2026-10-12

Goal active/incomplete; R01 turn106; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.

Closed: Actual finite MaintainedBackendHistory preserves both occupancy extension from an explicit earlier heap and freshness of every cell reached by the child dictionary. All twelve history constructors are covered, including fresh child stores, child/interval/graph deletion, array/set mutation, graph stores and ownership-separated auxiliary writes/deletions.

Exact domain: Fixed-vertex rebuild dependency: BEFORE maintained storage, occupancy extension from the explicit baseline and reachable child-cell freshness, plus actual finite maintained history. Fresh child stores derive baseline freshness through actual allocation; deletions restrict reachable rows. Foreign mutations frame the child dictionary by actual owners/types. No desired AFTER freshness, unchanged-after assumption or SourceOuterMemory.

Acceptance met for actual maintained-history preservation; setup/seed and whole rebuild composition remain open. No whole-scope promotion.

Focused Lean4.35.0-rc3 passed 1 compiled/494 exact cache hits, attempt6. Explicit states and owner transport resolved inference errors. Six logs/SHA retained; four roots and versioned binding registered for trusted capture/controller audit. Existing cache reused.

Controller boundary 182b0a487cda verified 1221 sources/9282 roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.

Residual and exact next lemma: Next sourceBackendSeed_childCellFreshDomain: initialize occupancy extension through actual setup and constructor/seed; use the existing constructor freshness theorem. Then derive sourceWholeRebuild_reachableChildCellsFresh from actual finite rebuild history and return allocation, combine scoped payload decoding and bind actual fixed-vertex caller graph/root enumeration. Semantic Jungle/parent/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.
