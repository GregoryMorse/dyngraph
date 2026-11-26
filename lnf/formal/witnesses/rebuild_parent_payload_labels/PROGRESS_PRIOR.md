# Current proof state — 2026-10-12

Goal active/incomplete; R01 turn107; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.

Closed: Actual setup and Tree constructor (including optional depth allocation) preserve input occupancy. Actual Tree/clock seed derives reachable child-cell freshness. Whole finite native rebuild composes seed, maintained loop history and return allocation to derive freshness of every reached child cell relative to its input heap. Actual root1 registration, chronological paired seed edges and native root enumeration establish scoped real-vertex payloads. Their fresh reached cells decode to List V, yielding a source-derived ChildLayout V and ChildMemory with encoded real-vertex lists.

Exact domain: Fixed-vertex edge-update caller scope, arbitrary live origin; actual initialization, finite registration and chronological seed operations; label Option V injective, virtual0/root1 and all V registered or root; actual sources array allocation and finite unordered native whole rebuild. Setup/seed freshness takes only BEFORE occupancy extension; whole rebuild derives it from reflexivity. Decoded payloads/layout come from executed source operations with no desired AFTER premises or SourceOuterMemory. No equality with the paper Jungle is asserted.

Acceptance met for whole rebuild freshness and actual caller child decoding; paper semantic correspondence remains open. No whole-scope promotion.

Focused Lean4.35.0-rc3 passed both targets, 1 compiled each/495 and 496 cache hits. Reserved identifier and map composition fixed; four logs/SHA retained; eight roots and versioned binding registered for trusted capture/controller audit. Existing cache reused.

Controller boundary d55a9b7592f3 verified 1222 sources/9286 roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.

Residual and exact next lemma: Next sourceRedSeqRegistration_wholeRebuildDecodedParentMemory: derive a semantic real-or-virtual parent layout/content from actual registered labels, native integer parent rows and executed parent writes, without AFTER label-range premises. Then bind current child/parent/clock memory to the exact paper Jungle and clock semantics. Timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.

Next tactic: define parent label-range over the actual pred dictionary; follow sourceRebuildDescend_childParentRows and treeAddCore_parent for assigned parents, retaining old entries. Compose prepare/scan/while, then decode the caller native parent rows.
