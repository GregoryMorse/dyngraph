# Current proof state — 2026-10-13

Goal active/incomplete; R01 turn136; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.

Closed: Four roots establish reverse parent-to-child incidence for exact fresh-node and edge payload updates and their actual native Tree.add_node/Tree.add_edge runs. Fresh registration appends the new child at the virtual root; real edge adoption removes it there and appends at the source. Virtual-root edge calls preserve child/parent dictionaries. Native output views are derived from executed writes, with no AFTER premise.

Exact domain: SnapshotParentChildReverse requires every integer parent entry to have its child in the corresponding stored row. Fresh-node preservation assumes BEFORE reverse incidence, node-child absence and an existing root row. Edge preservation assumes BEFORE reverse incidence and existing root/source rows; it needs neither uniqueness nor desired parent outcome. Native wrappers retain existing indexed ownership, actual fields, typed payloads and actual run premises. This is preservation at construction primitives, not a completed legal-history invariant.

Acceptance met for both actual construction primitives. Focused Lean4.35.0-rc3 passed the changed target; failed-attempt and passing logs/SHA retained. Four roots/versioned binding registered for trusted capture/controller audit. No whole-scope promotion.

Controller boundary acc60fa4cee1 verified 1276 sources/9421 roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.

Residual and exact next lemma/tactic: Next sourceRebuildScan_parentChildReverse: combine current joint key-domain/child-parent views with reverse incidence and induct over actual scan constructors using the new native primitive results. Then derive seed base and prepare/while/whole-rebuild propagation before caller interpretation. Jungle/clock correspondence, timestamp ordering, acyclicity, sorted traversal, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.
