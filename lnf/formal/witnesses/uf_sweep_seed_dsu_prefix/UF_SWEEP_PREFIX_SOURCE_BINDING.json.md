{
  "schema_version": 1,
  "claim_id": "red:inline:snapshot_binding",
  "status": "finite_leaf_checked_recursive_prefix_pending",
  "whole_scope_closed": false,
  "correction_applied": false,
  "reused_dsu_rows_leaf_sha256": "a72d21c4aa0147a97e5405af27582be05d4903a46fda2ee71bad69db22a4110e",
  "source_sha256": {
    "lnf/lnf_inc_unionfind.py": "6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50",
    "lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py": "9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96",
    "graph.py": "d619d7c2602c88341bcafcc5e6fd78ddb4f3cf53b4cc83448fb70bf2e732cebd"
  },
  "modeled_prefix_ast_sha256": [
    "c5136d8afbe3553f7e875ef5941479bc1864d3f2f5a05919b3fa445ec7bf9a5f",
    "510717c991aabce0d3f826a59beef94b9c58442bf6a9de6ef15b083cb39f2af1",
    "79fe930e0a420c9e18714e7f858396a1c82ed57345553ee26408a017bd0955a1",
    "d34fec657c6ca981d20fd2ec65dbd90394c7cec316de0bd11b0a041ff695d7bd"
  ],
  "unmodeled_suffix_ast_sha256": [
    "fef4e7d351dab02ae56a3f98945c73e08ab8b6d05868f025062d7838c391f3a4",
    "685bb7faf4512c7f47bf67c35fe3f73d0cead6dc0551b76ba9359d92d9ed12f7"
  ],
  "lean_modules_sha256": {
    "SourceUfSweepSeedDsuPrefix.lean": "ba8091b2b6775a036ffd6c114eef7ef85215b9d3026e30c1bdd8c545bc8f1c1a"
  },
  "proof_roots": [
    "LNF.Reducible.DfsD3.sourceUfSweep_seedDsuPrefix"
  ],
  "scope": "Chronological first four actual sweep statements. Derive predecessor dictionary identity through two comprehensions and zero writes; compose actual DSU call using SAME original predecessor keys; retain backend storage, graph registry, parent/type initial contents and DSU initial domain/item fields. BEFORE storage/registry and actual run only.",
  "residual": "Whole sweep and caller semantic correctness, semantic key completeness, physical iteration, private-origin closure for UF parent/type writes, recursive prefix gate and both papers remain open.",
  "recursive_prefix_validation": "pending_preserved_256MiB_failure_not_discharged_by_this_leaf"
}
