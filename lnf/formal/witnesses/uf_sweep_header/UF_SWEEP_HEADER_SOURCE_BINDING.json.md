{
  "schema_version": 1,
  "claim_id": "red:inline:snapshot_binding",
  "status": "finite_leaf_checked_recursive_prefix_pending",
  "whole_scope_closed": false,
  "correction_applied": false,
  "reused_prefix_memory_leaf_sha256": "19d3676f57e25ca92780b2d18fa143bc3d7d55d9ebce492b9530d369a98af52c",
  "source_sha256": {
    "lnf/lnf_inc_unionfind.py": "6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50",
    "lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py": "9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96",
    "graph.py": "d619d7c2602c88341bcafcc5e6fd78ddb4f3cf53b4cc83448fb70bf2e732cebd",
    "dfs.py": "46d6bb1f3fef0bac00701691f464bab92729156d3c08ca32b91e1d498f5c2f4c",
    "lnf/lnf_common.py": "8b4bc55d67b8b4599ff4395fb497c39974d113d9b39ede0708127ab524178f70"
  },
  "modeled_header_statements_ast_sha256": [
    "466e9450d6b41481523db361caad42e23a18cc8343501a2f10b405ff1087289d",
    "07213c9d4a7683958e184b01aafa0b3ee6b7ede59a29ce6de24c1bee93e82664",
    "e5834082465d2fe75beb6c97d850b22d47689ad9fa41dc4f173d622421974ed5",
    "48655f10d1c9db2bef41c41e93bb55128811581c936e474dbf8c25d035050955",
    "dcb7ddd1ee6257e87cf02a8d9cb8e036aeffb15a20da533dabc9b40c380e59b5"
  ],
  "unmodeled_outer_prefix_ast_sha256": [
    "4bccccc6bb3dffada0b71579c682a1452f9322cabd700674c9dc365100c9d658",
    "0662d168db2276970ab4a1ba04d5c5d19c1cf8e255d3cc64133c6a6061f96b98"
  ],
  "unmodeled_union_ast_sha256": "cb540721af24dd5fa421dca41e9999270b2a3e4991948a00d04406313b032089",
  "unmodeled_return_ast_sha256": [
    "685bb7faf4512c7f47bf67c35fe3f73d0cead6dc0551b76ba9359d92d9ed12f7"
  ],
  "lean_modules_sha256": {
    "SourceUfSweepHeader.lean": "3846627b1e3797b39e1373c12ee253cebfc45ef94626c737f0e452d647b20dc9"
  },
  "proof_roots": [
    "LNF.Reducible.DfsD3.sourceUfSweep_headerRunMemory",
    "LNF.Reducible.DfsD3.sourceUfSweep_seedHeaderMemory"
  ],
  "scope": "Actual UF header scratch allocation/comprehension, SELF removal/type write, REDUCIBLE type write and general nested work loop, including extra not-in-worklist guard and ValueError escape. Derive private closure/body freshness from BEFORE memory and fresh lp/types, immediately composed with actual prefix to derive premises.",
  "residual": "Outer skip/traversal, loopParent writes and ordered unions, return tuple/rebuild counters, semantic loop correctness, totality/physical iteration, recursive source gate, whole D3/caller/snapshot and both papers remain open.",
  "recursive_prefix_validation": "pending_preserved_256MiB_failure_not_discharged_by_this_leaf"
}
