{
  "schema_version": 1,
  "claim_id": "red:inline:snapshot_binding",
  "status": "finite_leaf_checked_recursive_prefix_pending",
  "whole_scope_closed": false,
  "correction_applied": false,
  "source_sha256": {
    "lnf/lnf_inc_unionfind.py": "6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50",
    "lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py": "9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96",
    "lnf/lnf_common.py": "8b4bc55d67b8b4599ff4395fb497c39974d113d9b39ede0708127ab524178f70"
  },
  "modeled_prefix_ast_sha256": [
    "c5136d8afbe3553f7e875ef5941479bc1864d3f2f5a05919b3fa445ec7bf9a5f",
    "510717c991aabce0d3f826a59beef94b9c58442bf6a9de6ef15b083cb39f2af1",
    "79fe930e0a420c9e18714e7f858396a1c82ed57345553ee26408a017bd0955a1"
  ],
  "unmodeled_suffix_ast_sha256": [
    "d34fec657c6ca981d20fd2ec65dbd90394c7cec316de0bd11b0a041ff695d7bd",
    "fef4e7d351dab02ae56a3f98945c73e08ab8b6d05868f025062d7838c391f3a4",
    "685bb7faf4512c7f47bf67c35fe3f73d0cead6dc0551b76ba9359d92d9ed12f7"
  ],
  "nonheader_constant_binding_ast_sha256": "f0b5345998f457a40c4c9e0a5eba9cf6ee2a00b4ae39875921452334888c0920",
  "reused_sweep_inputs_leaf_sha256": "6c9cd90f4e945bced441a93f5bb88e2d3ae5d4822de748b2319d3fe6941d606b",
  "lean_modules_sha256": {
    "SourceUfSweepParentTypeSeed.lean": "26491087b97e387b7a0b8ad9dcf0ac484b4fcb5ea846a92d080370fbb240c272"
  },
  "proof_roots": [
    "LNF.Reducible.DfsD3.sourceUfSweep_parentTypeSeed"
  ],
  "scope": "Actual two constant comprehensions in source evaluation order, each reading predecessor dictionary key order, allocating empty dictionary and executing native writes; then actual parent and type zero overrides. NONHEADER native integer zero. Derive same predecessor domain, contents, maintained backend storage and predecessor registry from ordinary BEFORE storage/registry and actual seed run.",
  "residual": "DSU constructor and sweep loop/results, chronological caller initializer/history, whole D3 and both papers incomplete. Exact iteration-order and semantic graph-key completeness require caller dictionary representation; content theorem uses actual key order with no uniqueness/completeness assumption.",
  "recursive_prefix_validation": "pending_preserved_256MiB_failure_not_discharged_by_this_leaf"
}
