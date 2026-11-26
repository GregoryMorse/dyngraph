{
  "schema_version": 1,
  "claim_id": "red:inline:snapshot_binding",
  "status": "finite_composition_checked_recursive_ancestor_pending",
  "source_sha256": {
    "lnf/lnf_inc_unionfind.py": "6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50",
    "lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py": "9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96"
  },
  "checked_predecessor_files_sha256": {
    "UF_REBUILD_NORMAL_SOURCE_BINDING.json": "0f482ac8f245a5247b9e8e630500f2aba0726518dd9ebcd427575ee71b1b3918",
    "UF_INSERTION_VALUES_SOURCE_BINDING.json": "c2789f45bda207597aa1584364f858c230bde218805159e92fb77c7bfb30dcac"
  },
  "lean_modules_sha256": {
    "SourceUfRebuildNormal": "072e178599370a7e3888dbc8d9cfff4b0687b79534d24bb1e06d4fe459a5e4b8",
    "SourceUfInsertionValues": "8121985d03812a28012b6284ecc7c9d300d6c9116014807f241e6fae646e5f72",
    "SourceUfRebuildSweepSnapshot": "a9a6ccfd412af595a51f61b021a8295475a6c4ed4b6d7348032f064fea6a12fb",
    "SourceUfRebuildCaptureDfs": "0e41164c2d2bd477ab151aae90e1d9dbce6c33a10d8eb70d2e2f1ee8bfead339"
  },
  "proof_roots": [
    "LNF.Reducible.DfsD3.sourceUfRebuild_sweepSnapshotReads",
    "LNF.Reducible.DfsD3.sourceUfRebuild_counterSuffixSnapshotReads",
    "LNF.Reducible.DfsD3.sourceUfRebuild_sweepCounterSnapshotReads",
    "LNF.Reducible.DfsD3.sourceUfRebuild_sweepCounterCaptureDfs"
  ],
  "scope": "Actual full normal UF sweep/unpack/three receiver writes and Counter suffix preserve SAME BEFORE native six-field DFS snapshot reads; actual subsequent prepared UF capture derives saved DFS contents, saved tuple and retained live reads.",
  "before_domain": "Ordinary BEFORE caller graph storage, private receiver ownership and native DFS snapshot reads, plus SAME chronological actual sweep/suffix/capture. No desired AFTER frame, reads, contents, ownership, SourceOuterMemory or full capture-boundary UF payload premise.",
  "native_boundary": "Existing native dictionary/Counter/library/import semantics; no new source transition or runtime layer. Counter/library and physical realization, valid dictionary/type histories, semantic correctness and totality separate.",
  "whole_scope_closed": false,
  "correction_applied": false,
  "recursive_source_binding_validation": "pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate",
  "residual": "Bind loop-parent/type/DSU forest/count payloads from actual sweep/suffix and full capture/restore caller; actual DFS-produced read existence, unrestricted legal histories, D1/D2 repair/caller, physical/cost/totality and both papers remain open."
}
