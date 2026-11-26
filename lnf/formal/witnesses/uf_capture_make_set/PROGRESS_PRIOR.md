# Current proof state — 2026-10-09

Goal active: both papers, reducible first; completion flags false. snapshot_binding/whole D3 partial; correction prepared/unapplied.

Closed this batch: sourceOfflineDsuItemRun_oldOwners derives original owner retention from fresh allocation and literal constructor writes. sourceUfMakeSetRun_privateExceptForest proves every original private heap object/owner except changing forest token72 survives both actual makeSet branches. Separation follows incompatible BEFORE ownership plus StorageLive, not an address oracle. sourceUfMakeSetRun_arrayRegistry transports dictionary/list registries. sourceUfMakeSetRun_savedMemoryFrame preserves captured UF/DFS saved-memory roles/cells: saved tokens7/30/31/33/34 differ from72. A universal private frame would be false because forest72 changes. Actual capture already derives the saved-memory premise; complete caller composition remains open.

Focused Lean4.35.0-rc3 commit470d5ce: SourceUfMakeSetSavedMemory passes first attempt, 1 compiled/239 exact cache hits. Four public roots/imports registered; byte-exact log/SHA in witnesses/uf_make_set_saved_memory. UF_MAKE_SET_SAVED_MEMORY_SOURCE_BINDING.json preserves predecessor original graph.py bytes/makeSet/item constructor ASTs. Queue refreshed from matching audited ledger; WIP pending controller audit; whole statuses unchanged.

Reuse audited SourceUfRejectionWitness and existing complete UF-only helper/whole-item/depth-mode proofs. No replay or full audit run.

Next exact lemma: sourceUfCapture_makeSet_savedMemory. Signature: ordinary BEFORE maintained storage/forest role and actual capture plus makeSet imply final UfInsertionSavedMemory. Tactic: sourceUfInsertionCapture_history/projection derives captured live storage; oldOwners transports original forest72; capture existing-object frame binds forest read; sourceUfInsertionCapture_savedMemory plus sourceUfMakeSetRun_savedMemoryFrame finish. Acceptance: makeSet caller receives capture-derived inputs, with no AFTER oracle. Then compose remaining actual add_node graph/DFS/loop writes.

Residual: full registration/DFS/sweep/rebuild/shared rejection and graph/fresh keys; constructor/caller original item/self separation; whole D3/all17 legal reads; D1/D2/accepted repair/caller/totality/native/physical/cost and both completion gates. No whole row promoted.
