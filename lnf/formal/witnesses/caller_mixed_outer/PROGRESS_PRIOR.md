# Current proof state — 2026-10-17

Goal active/incomplete; R01 turn216; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.

Closed: dfsSnapshotReads_hierarchyValues extracts semantic child/parent contents from ordinary BEFORE hierarchy memory; dfsSnapshotReads_hierarchyMemory reconstructs current hierarchy at actual fresh row/parent addresses using native reads and ownership. sourceRedSeqDeletionRun_retainedNonTree_snapshotGraphReads derives same snapshot payload plus updated graph/domain through complete accepted deletion. sourceRetainedMixedCalls_snapshotGraphReads inducts over actual rejected insertions and accepted non-tree deletions with changing edge lists. sourceRetainedMixedCalls_fromHierarchy derives its payload invariant from ordinary initial hierarchy and returns current hierarchy, snapshot, semantic graph/domain and tree-object preservation.

Exact domain: General represented fixed semantic vertices/tree, root label1, ordinary initial caller/domain/graph/hierarchy/snapshot reads. Actual rejected insertions require an absent pair and current root-or-incidence guards. Actual accepted non-tree deletions require current surviving incidence; final edges are the chronological filtered edge list. Native row addresses/set enumeration may change. No constructor-star restriction, valid Configuration or AFTER interface oracle is assumed; SourceOuterMemory is not a premise.

Acceptance met for general native snapshot/graph/hierarchy through mixed calls. Lean4.35.0-rc3 passed: two changed modules, all logs/SHA and exact cache counts retained. Five roots/versioned binding registered for trusted capture/controller audit; no whole row promotion.

Controller boundary 20e380152557 verified 1446 sources/9864 roots. Queue refreshed from its hash-matching audited ledger.

Residual and exact next lemma/tactic: Whole R01/D3/snapshot_binding partial. Next sourceRedSeqStateRegistration_mixedCalls_currentOuterReads: bind this mixed history to actual constructor/registration/seed, reconstruct all17 fields from preserved payload shapes and current rows, then review whole R01. Arbitrary accepted/adopting updates and seeded-graph Configuration validity remain. D1/D2, repair/caller correctness, totality, physical/cost, sorted rebuild, unapplied UF correction and both papers remain open.
