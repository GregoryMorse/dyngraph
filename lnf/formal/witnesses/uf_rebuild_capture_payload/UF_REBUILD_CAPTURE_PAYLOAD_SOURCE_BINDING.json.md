{
  "schema_version": 1,
  "claim_id": "red:inline:snapshot_binding",
  "status": "finite_composition_checked_recursive_ancestor_pending",
  "source_sha256": {
    "lnf/lnf_inc_unionfind.py": "6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50",
    "lnf/formal/corrected/uf_rejection_v1/lnf_inc_unionfind.py": "9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96"
  },
  "checked_predecessor_files_sha256": {
    "UF_SWEEP_DICTIONARIES_SOURCE_BINDING.json": "59c473d1c829aa465d7bcef5fcac9771904c9d205106c239368397281d7fb0b7",
    "UF_REBUILD_SNAPSHOT_SOURCE_BINDING.json": "c51cd820710fb4d19c5ad82b17a85c6d739434756f26113f24b8d43582d012ab"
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
    "SourceUfSweepReturnDictionaries": "781f1cb052263a4b9c0d5c2badc7b6e9abaa7a540ccb49c9d87e831f36f969cc",
    "SourceUfRebuildSweepSnapshot": "a9a6ccfd412af595a51f61b021a8295475a6c4ed4b6d7348032f064fea6a12fb",
    "SourceUfRebuildCaptureDfs": "0e41164c2d2bd477ab151aae90e1d9dbce6c33a10d8eb70d2e2f1ee8bfead339",
    "SourceUfLinkRestore": "b0812508dff04e90511c1923fd0a143cc85596621b5004466ac8b2e528f01389",
    "SourceUfRebuildCounters": "695fca8714b5bf79ac3b191446f956135901a727ad4fceed7e4d1afbfd6427df",
    "SourceUfRebuildSweepResult": "66850751da350d1b0b0f2e59df30a6796f1ebbd277d79175d585899417ce590f",
    "SourceUfRebuildPayloadShapes": "f3755044e96a50c8e5b8cb59fe76567686cf695e7cdfb1b15dd3a67481f2246d",
    "SourceUfRebuildCapturePayload": "96780b4fb3b7fc80dc05527aca04fb093e5791e1ed0face157743a9f1c0ce0b4"
  },
  "proof_roots": [
    "LNF.Reducible.DfsD3.sourceUfRebuild_sweepDictionaries",
    "LNF.Reducible.DfsD3.sourceUfRebuild_counterSuffixDictionaryFrame",
    "LNF.Reducible.DfsD3.sourceUfRebuild_counterSuffixCounts",
    "LNF.Reducible.DfsD3.sourceUfRebuild_sweepCounterPayloadReads",
    "LNF.Reducible.DfsD3.sourceUfRebuild_sweepCounterCapturePayload"
  ],
  "scope": "Actual normal sweep receiver assignments preserve produced parent/type/forest dictionary shapes. Counter suffix preserves all preexisting dictionaries and produces an integer triple counts array. SAME chronological sweep/suffix derives full native non-link UF payload reads and actual prepared capture contents, with SAME pre-sweep DFS payload.",
  "before_domain": "Shape roots use BEFORE storage/registry or ordinary dictionary typing and actual transitions; counts shape uses actual suffix only. Full payload roots use BEFORE caller graph storage, private receiver ownership and DFS snapshot reads, plus actual chronological sweep/suffix/capture at the same targets. No full UF capture-boundary reads, intermediate or AFTER typing/contents/frames/ownership or SourceOuterMemory premise.",
  "native_boundary": "Existing native Counter/dictionary/get/list/receiver-attribute semantics; actual capture and library transitions. UF dictionary values are whatever the run produced. Link rows, forest item/reference validity, semantic correctness, physical realization and totality remain separate.",
  "whole_scope_closed": false,
  "correction_applied": false,
  "recursive_source_binding_validation": "pending_preserved_256MiB_failure; finite source/predecessor file/module checks do not discharge recursive gate",
  "residual": "Derive actual sweep forest entries/reference-item typing through mutable DSU operations and compose captured links/full restore caller. Full legal histories, DFS-produced read existence, D1/D2 repair/caller, dictionary integer-value/domain and DSU semantic invariants, library/physical/cost/totality and both papers remain open."
}
