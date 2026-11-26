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
  "rebuild_ast_sha256": "76d38fab211b014db7ce22f23f26f98116b9b490b0ffda41b542a7f3c4eea434",
  "modeled_first_statement_ast_sha256": "3e26136f84736b70bd79c60976ba187bd335b36b179be1ed978bd4fd64854c85",
  "unmodeled_suffix_ast_sha256": [
    "c9f8cc97c7f4a9a0455189fd98e21c7bcd0b1d00138a1e2a56eca5c1b545e280",
    "f0f8efc58da939cb5ff4e4496324f7833df197bbf0cff9bb8f65df2f530254f9",
    "c14be02efcf470b77921d7bcf017faebf79c8c9524603eaf6806f68c7a418213",
    "0d9ce5cec734a5ba999729f49c7f6030890128d4210dab937913371529c0e656",
    "6960d4e848a0dc97b58f5f830c9ad36cacd0a3f84d5a8c3e91055b3e06c6cd34",
    "0684c793efe70f199ce86d2621911af554e5da0ee9087078ddc961f2c61aa0f9",
    "acbc605e61625fc4fc7da690969f72d5691eea2357433342acef8716b7a05f23"
  ],
  "reused_initializer_leaf_sha256": "4c879d78c7d31236433bc69b519ed8f9ba00ecddf924ba8f8054925693daa048",
  "lean_modules_sha256": {
    "SourceUfRebuildDfsResult.lean": "bcfbec7271026014480f742d740a8d4a9911aed7d9720eef45532e111dd45080"
  },
  "proof_roots": [
    "LNF.Reducible.DfsD3.sourceUfRebuild_dfsResultFields",
    "LNF.Reducible.DfsD3.sourceUfRebuild_dfsInputFields"
  ],
  "scope": "Native integer self.root, [root] allocation before self.succ evaluation, existing actual DFS setup/seed/while/return tuple witness, native arity-three unpack and left-to-right dfs_tree/dfs_int/dfs_revint writes. Normal finite first statement only; no totality claim.",
  "finite_dependency": "Bind actual returned DFS values and preserve root/graph input fields for UF rebuild constructor/history path.",
  "recursive_prefix_validation": "pending_preserved_256MiB_failure_not_discharged_by_this_leaf",
  "residual": "Actual UF sweep/counter suffix, complete initializer/legal fixed-vertex history, scratch/DSU layout, whole D3 and both papers remain open."
}
