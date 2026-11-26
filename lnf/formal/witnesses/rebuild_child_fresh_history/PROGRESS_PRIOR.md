# Current proof state — 2026-10-12

Goal active/incomplete; R01 turn105; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.

Closed: Actual Tree constructor establishes freshness of every child cell reached from its successor dictionary. Actual default Tree.add_node preserves this reachable-cell domain: the assigned node reaches its freshly allocated cell, retained dictionary entries preserve old freshness, and parent write/root-array append frame the successor dictionary by actual ownership/types. Occupancy extension follows actual allocation, replacement and attribute writes, transporting allocator freshness to an explicit earlier heap.

Exact domain: Fixed-vertex rebuild dependency: BEFORE occupancy extension from the explicit input heap. Constructor uses its actual allocation/field-store sequence with no AFTER reads; node insertion additionally uses BEFORE maintained storage and reachable child-cell freshness. No arbitrary child dictionary replacement, desired AFTER freshness or SourceOuterMemory. Occupancy extension through complete setup/constructor/rebuild history remains to be composed.

Acceptance met for constructor and insertion freshness; complete history composition remains open. No whole-scope promotion.

Focused Lean4.35.0-rc3 passed 1 compiled/493 exact cache hits, attempt2. Unavailable by_contra replaced with explicit case split. Two logs/SHA retained; seven roots and versioned binding registered for trusted capture/controller audit. Existing cache reused.

Controller boundary c949ea45d057 verified 1220 sources/9275 roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.

Residual and exact next lemma: Next maintainedHistory_childCellFreshDomain: compose occupancy extension and reachable child freshness through actual maintained history, whose child stores allocate fresh arrays and whose foreign writes are separated by owners. Initialize occupancy through actual setup/seed and preserve return allocation; derive sourceWholeRebuild_reachableChildCellsFresh. Combine with scoped payload decoding and bind actual fixed-vertex caller graph/root enumeration. Semantic Jungle/parent/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.
