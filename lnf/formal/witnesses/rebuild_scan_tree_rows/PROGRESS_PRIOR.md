# Current proof state — 2026-10-12

Goal active/incomplete; reducible first; R01 turn95; manual pauses only. D3/snapshot_binding partial; UF witness reused; correction prepared/unapplied.

Closed existing-row descent batch saved before manual pause: sourceTreeAddNode_oldParentRow, sourceTreeAddEdge_oldParentRow, sourceRebuildTuplePush_treeRowDomain, sourceRebuildDescend_existingRowDomains, sourceRebuildTreeRowDomain_ownedReads. Other-key parent preservation composes actual node/edge writes; equal descended-child case uses derived exact new-child binding. Maintained registry yields owned child array and integer-parent reads.

Closed sourceRebuildVisitedInsert_treeRowDomain, sourceRebuildTreeRowDomain_treeFrame, sourceRebuildEnterClock_treeRowDomain, sourceRebuildPrepare_treeRowDomain. Actual visited insertion protects typed dictionaries/attributes. Actual clock receiver ownership derives interval-store/reverse-write tree frames. Fresh native/sorted iterator allocation preserves old objects; resume is literal identity.

Domain: BEFORE maintained storage and existing child/integer-parent row domain; actual source descent/preparation. Generic tree-frame helper is applied using operation-derived frames. No desired AFTER reads, SourceOuterMemory, semantic tree certificate or assumed unchanged after-state. Whole caller provenance remains residual.

Acceptance met for these exact dependencies. Lean4.35.0-rc3: existing rows passed 1 compiled/474 exact cache hits; preparation passed first attempt 1 compiled/475 exact cache hits. Both versioned bindings passed under unchanged 256MiB cap/default recursion. Logs/SHA and audit failure retained in witnesses/rebuild_prepare_tree_rows.

Last verified boundary e0f433310d7e: 1208 sources/9205 roots. Subsequent paused WIP audit failed because five public declarations lacked registration; all five plus four new preparation roots now registered. Queue refreshed from preserved hash-matching audited ledger. Nine roots WIP pending Stop capture/controller audit; whole statuses unchanged.

Next sourceRebuildScan_treeRowDomain: BEFORE storage/existing row domain plus actual scan -> AFTER row domain. First derive native-next and exit-clock row frames, use skip induction, descent preservation and exhausted clock frame. Then actual pop, pending/visited induction and seed root derive whole caller domains.

Residual: caller/visited child-parent domains; clock ordering/reverse exactness; Jungle/parent/clock correspondence; sorted traversal; remaining12; whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.
