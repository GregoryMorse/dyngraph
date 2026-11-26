{
  "schema_version": 1,
  "claim_id": "red:inline:snapshot_binding",
  "status": "finite_leaf_checked_recursive_prefix_pending",
  "whole_scope_closed": false,
  "correction_applied": false,
  "source_sha256": {
    "lnf/lnf_inc_unionfind.py": "6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50",
    "lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py": "9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96"
  },
  "sweep_call_statement_ast_sha256": "c9f8cc97c7f4a9a0455189fd98e21c7bcd0b1d00138a1e2a56eca5c1b545e280",
  "sweep_body_ast_sha256": "45506000b151daea373fee717cf8384cace43dd8d378674ff6b1f4a091d65fb8",
  "reused_rebuild_leaf_sha256": "d0302879958e15f5ebbf053bcd1dd6da1e48cb909e9d6d612596d28610567874",
  "lean_modules_sha256": {
    "SourceUfRebuildSweepInputs.lean": "4e0f8f48fb4938cf89cb337a68f541756a2c14b92e6d810423a966b59505af37"
  },
  "proof_roots": [
    "LNF.Reducible.DfsD3.sourceUfRebuild_sweepInputs",
    "LNF.Reducible.DfsD3.sourceUfRebuild_sweepArguments_exact"
  ],
  "scope": "Only native left-to-right evaluation of self.pred, self.dfs_tree, self.dfs_int, self.dfs_revint at second rebuild statement. Before-state graph registries/live/private caller ownership and predecessor field plus SAME actual DFS first statement derive native argument tuple, backend storage, predecessor registry and caller owner. No AFTER premise.",
  "unmodeled": "Sweep body, return tuple/unpack and lp/loopParent/looptype assignment; rebuild counters and suffix; initializer/legal-history closure; whole D3 and both papers.",
  "recursive_prefix_validation": "pending_preserved_256MiB_failure_not_discharged_by_this_leaf"
}
