# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn14, user-controlled pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed treeRemoveWrite_registryDictionaryFrame and treeAddWrite_registryDictionaryFrame: actual child-array mutation and role-separated parent/level writes preserve a BEFORE typed owned dictionary whose role differs from parent/level dictionaries. Every native entry and absent key is protected.

Closed sourceOuterStart_registryDictionaryFrame: actual insertion startup preserves entire child and interval dictionary objects through fresh visited allocation, window allocation and reparenting. Domain: BEFORE CallerGraphStorage, GraphInputReads and ordinary SourceOuterReads; SourceOuterMemory derived internally. No desired AFTER premise or inverse native-key-to-semantic-label assumption. Fixed-vertex EDGE scope only.

Focused Lean4.35.0-rc3 pass: 1 compiled/345 exact cache hits. Three roots/import/axiom prints registered; DFS_REGISTRY_DICTIONARY_FRAME_SOURCE_BINDING checks unchanged predecessors. Both logs/SHA retained witnesses/dfs_registry_dictionary_frame; attempt1 placeholder diagnostic repaired, attempt2 passed.

Controller audit 15b71304d446 passed: 1122 sources/8912 roots, including previous nine insertion-semantic/rollback/caught-history roots. Queue refreshed from hash-matching audited ledger. Current three roots WIP pending trusted Stop capture/controller audit; whole ledger statuses unchanged.

Next lemma sourceEntryStart_registryDictionaryFrame: compose actual visited mutation, entry timestamp array/reverse-dictionary writes and private mode write frames, using typed-object distinction and owner separation. Then sourcePendingEntry_registryDictionaryFrame and actual tail/Reach/body induction. Acceptance: entire child/interval dictionary objects preserved through actual literal insertion, transporting native-key coverage without an inverse-label assumption.

Residual: whole R01 accepted/probe chronological caller coverage, semantic-node address layout/reachable cleanup incidence, all17 Jungle/clock/root/bindings/callbacks; whole D3/snapshot_binding; UF constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.
