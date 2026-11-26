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
  "initializer_ast_sha256": "279a8e65452ce3a596a9f0b1f5067b12232dd7da476d97fa1bd884a28eaadae3",
  "modeled_prefix_ast_sha256": [
    "9c8851deb1767efbddb1bfa1220b86505cfc9b4c087543d598974d8279cfb6d2",
    "61fc382800f5613d3540c884fcf925f31b00da7a4ab9eb866d6e36e6750f986c",
    "b03d05d81bfc83b2144aea2db8074af691f9b1699be8350c09bacde216973edc",
    "87c951a2f3e3bd1f84875c4ad4b3bca0491ae6641b99b59a9c793dc300b28ed4",
    "da1bd57203649690d530c8fb471cc3337b98fa8befbea3574f7b5629c81660c3"
  ],
  "unmodeled_trailing_rebuild_call_ast_sha256": "ea116617170a4b1dcd48074b7dbd317625c9ddb54313653c604d0fcfa39aa777",
  "reused_escape_leaf_sha256": "36bd2a94130f8c5a1537d91dc793181a27dadc77e34077cc5638ca2d1146b430",
  "lean_modules_sha256": {
    "SourceUfRejectBoundObservations": "019c3e4fb55d0da2b34cea31e829a7beefea5748c7012254b176764602ca58a8",
    "SourceUfInitGraphPrefix": "100f0ab1eb49e1d39470509a7a27d35a25101ca26558b192ece0c5d7a370976e"
  },
  "proof_roots": [
    "LNF.Reducible.DfsD3.sourceUfReject_dryEscape_boundObservations",
    "LNF.Reducible.DfsD3.sourceUfInitGraphPrefix_graphReceiverReads"
  ],
  "scope": "Native integer root, native attribute receiver; literal root and factor writes, RHS empty set then singleton dictionary for succ and pred, left-to-right chained zero counter writes; ends BEFORE _rebuild(). Existing native allocation and owned attribute-write semantics reused.",
  "finite_dependency": "Derive original self.succ/self.pred and rejected_ops reads needed by the prepared normal ESCAPE caller theorem from chronological initialization; only their initial origin is proved here.",
  "recursive_prefix_validation": "pending_preserved_256MiB_failure_not_discharged_by_this_leaf",
  "residual": "Carry reads through actual _rebuild and legal history; scratch/forest/DSU layout, other rejection paths, whole D3, D1/D2, accepted caller correctness, totality and physical/cost remain open."
}
