# Current proof state — 2026-10-12

Goal active/incomplete; R01 turn102; manual pauses only; reducible first.

Closed: Actual real-node and virtual-root native scans preserve the fresh-cell scoped child payload domain through arbitrary skips, actual decoded child descent, and actual exhaustion clock writes. Real child labels come from GraphInputReads or the owned root list and executed iterator reads, rather than a per-descent child oracle.

Exact domain: Fixed-vertex native traversal; BEFORE maintained storage, scoped payloads, private stack2/cursor11 owners and actual cursor contents. Real scans use source graph reads; virtual-root scans use private8 root-list contents whose entries are real labels. No desired AFTER premises or SourceOuterMemory.

Acceptance met: both native scan branches conserve scoped child labels across arbitrary executed skips and descent/exhaustion, deriving realness from source iterator semantics. No whole-scope promotion.

Focused Lean4.35.0-rc3 passed 1 compiled/490 exact cache hits, attempt2. First attempt exposed implicit semantic-node and intermediate-heap inference; explicit bindings fixed both. Two logs/SHA retained. Two roots and versioned binding registered WIP for trusted capture/controller audit.

Controller boundary e10c4e72fdf7 verified 1217 sources/9269 roots; hash-matching immutable ledger used to refresh queue; both papers incomplete.

Residual and exact next lemma: Next sourceRebuildWhile_scopedChildPayloadLabelDomain: compose these two scan branches with semantic pending pop/prepare provenance and scoped pop/prepare preservation through finite while. Derive reachable child-cell freshness relative to seed origin, then whole-caller encoded rows. Semantic Jungle/parent/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.
