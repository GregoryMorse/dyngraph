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
    "SourceUfRowEntryFrames": "0159b648c628b8059531796062a2a0f06357a365a8c5a08b9310dee6c4dce8e6",
    "SourceUfSweepHeader": "3846627b1e3797b39e1373c12ee253cebfc45ef94626c737f0e452d647b20dc9",
    "SourceUfSweepOuter": "4342f3bca4121d4ac354356c6478910d7a5cc8683cc4e803f5c69b2a25bc58eb",
    "SourceUfSweepSeedDsuPrefix": "ba8091b2b6775a036ffd6c114eef7ef85215b9d3026e30c1bdd8c545bc8f1c1a",
    "SourceUfSweepReturn": "4e67f1bdd6776632c86f983c8bae0296a4989870cdc7360a783e83336d7786f0",
    "SourceUfSweepDictionaries": "60ae8f6387df89e7f8712e20c0c6316a0b39b2a5d607550523691ff5aa2764a9",
    "SourceUfSweepReturnDictionaries": "781f1cb052263a4b9c0d5c2badc7b6e9abaa7a540ccb49c9d87e831f36f969cc"
  },
  "proof_roots": [
    "LNF.Reducible.DfsD3.sourceUfSweep_headerDictionary",
    "LNF.Reducible.DfsD3.sourceUfSweep_outerDictionary",
    "LNF.Reducible.DfsD3.sourceUfSweep_outerParentTypeDictionaries",
    "LNF.Reducible.DfsD3.sourceUfSweep_traversalDictionaries",
    "LNF.Reducible.DfsD3.sourceUfSweep_returnDictionaries"
  ],
  "scope": "Actual header and outer sweep preserve native dictionary typing through either verdict. Actual seed constructor, chronological traversal and return allocation derive parent/type/forest dictionary shapes and exact three-reference return tuple.",
  "before_domain": "Header/outer: ordinary BEFORE dictionary typing and actual run, with no freshness or alias-separation premise. Traversal/return: ordinary BEFORE MaintainedBackendStorage and predecessor GraphCellRegistry, actual seed/traversal/return. No intermediate or AFTER typing, contents, frame, reads, ownership or SourceOuterMemory premise.",
  "native_boundary": "Existing native dictionary/set/attribute/allocation transitions, both outer verdicts, actual DSU find and ordered union frames. Dictionary contents can change; type preservation is not integer-value, domain, DSU correctness, physical realization or totality.",
  "whole_scope_closed": false,
  "correction_applied": false,
  "recursive_source_binding_validation": "pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate",
  "residual": "Bind normal receiver writes and counts array typing; construct actual endpoint full UF payload reads and compose capture/restore. Dictionary integer-value/domain and DSU invariants, DFS-produced read existence, unrestricted histories, D1/D2 repair/caller, physical/cost/totality and both papers remain open."
}
