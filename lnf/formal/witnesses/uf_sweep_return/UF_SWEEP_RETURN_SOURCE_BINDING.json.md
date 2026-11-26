{
  "schema_version": 1,
  "claim_id": "red:inline:snapshot_binding",
  "status": "finite_leaf_checked_recursive_prefix_pending",
  "whole_scope_closed": false,
  "correction_applied": false,
  "reused_outer_leaf_sha256": "56106cf7c7511d8015e1042db3f9fc4b6e311babef75c3fa3f92086d3e1f66e6",
  "source_sha256": {
    "lnf/lnf_inc_unionfind.py": "6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50",
    "lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py": "9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96"
  },
  "return_ast_sha256": "685bb7faf4512c7f47bf67c35fe3f73d0cead6dc0551b76ba9359d92d9ed12f7",
  "lean_modules_sha256": {
    "SourceUfSweepReturn.lean": "4e67f1bdd6776632c86f983c8bae0296a4989870cdc7360a783e83336d7786f0"
  },
  "proof_roots": [
    "LNF.Reducible.DfsD3.sourceUfSweep_returnMemory",
    "LNF.Reducible.DfsD3.sourceUfSweep_returnTuple",
    "LNF.Reducible.DfsD3.sourceUfSweep_returnCallerStorage"
  ],
  "scope": "Actual normal traversal then tuple allocation in lp/loopParent/looptype order; derive private memory, original freshness, exact tuple/native role and caller storage preservation. ValueError paths have no return tuple.",
  "residual": "Rebuild tuple unpack and receiver field assignments/counters, chronological caller history/layout, semantic loop correctness, totality/physical, recursive source gate, whole D3/snapshot and both papers.",
  "recursive_prefix_validation": "pending_preserved_256MiB_failure_not_discharged_by_this_leaf"
}
