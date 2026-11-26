# Corrected ordinary BFS claim reconciliation

This map covers arXiv:2604.12370's corrected ordinary BFS argument. The archive
of the original claim IDs is [the completion ledger](../../COMPLETION_LEDGER.json).
The corrected manuscript stays in the ignored paper directory. It identifies
the same fixed-root directed graph and uses the indexed routines in the table
below. All Lean names in the tables are relative to `DynamicLexBFS`.

## Input, state and computational model

The vertex enumeration covers the vertex type without duplicates and contains
the fixed root. Each successor row lists exactly the graph's outgoing neighbors
without duplicates. The executable edit sets or clears one arc in the two ordered
indexes. The certificate order contains just the vertices reachable from the
root, starts at slot 1, and uses levels starting at 0. A registered vertex can
temporarily hold an internal sentinel parent during an edit. The published
certificate projects only installed tree arcs.

The accounting theorem uses the unit-dictionary word-RAM [model](MODEL.md).
The indexed procedures supply their actual control, adjacency examinations,
row construction, journal and cleanup costs. The charge counter and proof
trace describe the execution. Neither needs to be stored by the pseudocode.
Storage therefore measures occupied fixed-size records, including overlapping
live components. The ordinary BFS paper states a deterministic RAM charge
with the dictionary interface as a primitive. The separate LexBFS expectation
requires the retained-seed probability and request bounds.

## Definitions and mathematical results

| Claim ID | Corrected statement and checked declarations |
| --- | --- |
| BFS:01 | `ArxivBFSBridge.ValidView`: exact reachable domain, root with no parent and graph-valid parent arcs. `ArxivBFSBridge.parent_chain`: all parent chains terminate at the root. |
| BFS:02 | `ArxivBFSBridge.ValidView.shortest` relates every published level to a walk and all competing walk lengths. `ArxivBFSBridge.parent_chain` realizes that length in the tree. |
| BFS:03 | `ArxivBFSBridge.parent_minimal`: every reachable predecessor has level at least that of the selected parent. |
| BFS:04 | `ArxivBFSBridge.static_view` gives existence for a finite closed enumeration containing the root. `ArxivBFSBridge.nonunique_parent_choices` checks two distinct choices on the same graph. |
| BFS:05 | `ArxivBFSBridge.ThreePoint` is the displayed triple condition with index origin shifted by one. `ArxivBFSBridge.lex_to_bfs` specializes the rooted LexBFS characterization to that condition. |
| BFS:06 | `ArxivBFSBridge.level_blocks` and `OrdinaryBFSState.level_end` give the distance order and its threshold intervals. |
| BFS:07 | `ArxivBFSBridge.no_skipping_edge` rules out an arc to a descendant at least two tree edges below an ancestor. |
| BFS:08 | `OrdinaryBFSStaticAndSetup.static_bfs` gives the FIFO traversal bound of `20(1+n+m)` charge and `9n+1` extra records on supplied rows. `OrdinaryBFSPaperSpace.initialized_storage_and_history` adds graph registration and certificate construction within `120(1+n+m₀)`, before charging the update history. |
| BFS:09 | `ArxivBFSMonotonic.insertion_reach` and `ArxivBFSMonotonic.insertion_distances` preserve old reachability and bound distances from above after insertion. |
| BFS:10 | `ArxivBFSMonotonic.deletion_reach` and `ArxivBFSMonotonic.deletion_distances` exclude new reachability and bound post-deletion distances from below on the common domain. |
| BFS:11 | `ArxivBFSUnreachableInsertion.first_return_correct` and `ArxivBFSUnchangedInsertion.unchanged_correct` justify the insertion guards. `OrdinaryBFSInsertionCost.insert_full_work` connects them to the metered return. |
| BFS:12 | `ArxivBFSNonTreeDeletion.delete_nontree_correct` preserves the full state and three-point condition with the earliest-predecessor invariant. `OrdinaryBFSDeletionCost.delete_cost_inactive` identifies that branch on the metered call. |
| BFS:13 | `OrdinaryBFSUpdateWitnesses.insertion_connects_region`, `deletion_disconnects_subtree` and `deletion_reattaches_through_former_descendant` execute the corresponding branches. `OrdinaryBFSUpdateWitnesses.reached_region_has_entry` supplies the required outside entry for the third case. |
| BFS:14 | `OrdinaryBFSState.Valid`, `OrdinaryBFSState.inverse`, `OrdinaryBFSState.level_end` and `OrdinaryBFSPersistentRecords.persistent_records` identify the fields and the `12n` certificate and `16n+4m` published totals. `OrdinaryBFSPaperSpace.metered_candidate_entries` counts at most one candidate key per surviving arc. `OrdinaryBFSInsertionLifetime.insertion_lifetime` and `OrdinaryBFSDeletionLifetimeRecords.tree_deletion_records` expose the simultaneous update records. `OrdinaryBFSPaperSpace.insertion_boundary_overlap` and `OrdinaryBFSPaperSpace.deletion_boundary_overlap` account for two live boundary arrays. |
| BFS:16 | `OrdinaryBFSNumberingSweepWitness.family_sweep` gives the first-pass owner visits. `ArxivBFSNumberingLists.list_numbering_witness` gives unavoidable rewrites of distinct slots. |
| BFS:17 | `OrdinaryBFSSourceSCCWitness.source_sccs`, `sparse_quadratic_witness` and `virtual_root_has_different_domain` check the sparse graph, the `k(k+2)` explicit entries and the distinct source interface. |
| BFS:18 | `OrdinaryBFSPaperCuts.initialized_paper_cuts` gives `Maintains` at every prefix of the executed mixed history. Its certificate projects the depth-parent law and the validity of its tree. |
| BFS:19 | `OrdinaryBFSState.inverse` and `OrdinaryBFSState.level_end`, applied to those same prefix certificates, give both inverse laws, boundary meaning and contiguous levels. |
| BFS:20 | `OrdinaryBFSState.earliest_le` and `OrdinaryBFSState.parent_order` give the parent-index tie rule. `OrdinaryBFSPublishedLocality.retained_history` gives the retained prefix and inactive-case stability. |
| BFS:21 | `ArxivBFSInsertionGuard.no_missing` and `OrdinaryBFSInsertionWindow.guard_defined` supply the defined guard reads and owner boundaries; `OrdinaryBFSInsertionEntry.insert_terminates` covers all insertion exits. |
| BFS:22 | `OrdinaryBFSIndexedInsertionParent.parent_fast_refines` checks the indexed skip. `OrdinaryBFSInsertionReadTrace.owner_reads` and `OrdinaryBFSInsertionSweepReads.first_reads`/ `second_reads` trace the owner loop and its first two phases. |
| BFS:23 | `OrdinaryBFSInsertionReadTrace.emission_reads` and `OrdinaryBFSInsertionResultState.insert_preserves_joint_state` give the local emission and the complete returned fields. |
| BFS:24 | `OrdinaryBFSIndexedInsertionScan.scan_refines_cost`, `OrdinaryBFSIndexedInsertionQueues.schedule_flag_count`, `schedule_refines` and `rotate_refines` check the offer, exclusion and queue changes; `OrdinaryBFSInsertionWholeReads.metered_reads` identifies every counted access. This grain counts visits with multiplicity. |
| BFS:25 | `OrdinaryBFSIndexedLevelExit.finish_refines`, `OrdinaryBFSIndexedInsertionSuffix.suffix_refines` and `OrdinaryBFSInsertionCost.insert_full_work` give the actual layer exits, bounded continuation and exact certificate. |
| BFS:26 | `OrdinaryBFSGraphEdit.edit_correct`, `OrdinaryBFSGraphStep.updated_input`, and `OrdinaryBFSDeletionCost.prepare_meter_active`/ `delete_cost_inactive` connect both post-edit rows and the old certificate to the correct guard. |
| BFS:27 | `OrdinaryBFSDeletionLinkedScan.linked_subtree_walk`, `OrdinaryBFSIndexedIncoming.incoming_refines`, `OrdinaryBFSPublishedLocality.deleted_reads` and `OrdinaryBFSPaperSpace.metered_candidate_entries` give prescan traversal, fields, exact examined arcs and ancestor hops. |
| BFS:28 | `OrdinaryBFSIndexedDeletion.prepare_active`, `OrdinaryBFSMeteredOwner.owner_meter_refines` and `OrdinaryBFSDeletionSecondLayer.second_window_exact` check detachment, both ordered arms and advancement. |
| BFS:29 | `OrdinaryBFSIndexedRepair.repair_refines` and `OrdinaryBFSDeletionPublication.indexed_deletion_publishes` link the actual repair to the exact published order, tree, levels and boundaries. |
| BFS:30 | `OrdinaryBFSDeletionCleanupEntry.terminal_cleanup`, `OrdinaryBFSRepairReadTrace.cleanup_keys` and `OrdinaryBFSDeletionCost.delete_full_work` give the stopping and exact reverse-cleanup results with termination. |
| BFS:34 | `OrdinaryBFSPaperCuts.initialized_paper_cuts` returns `QueryReady` on the same stored cut. `OrdinaryBFSHistoryQueries.certified_queries` gives reachability in two operations, unreachable output in four, and a shortest path of `d+1` vertices in `6d+10` operations by `OrdinaryBFSPathQuery.vertices_count`. |
| BFS:35 | `OrdinaryBFSFigureWitness.figures_replay` runs initialization, insertion and deletion and checks the displayed fields. |
| BFS:37 | `OrdinaryBFSPublishedLocality.inserted_frame`, `deleted_frame` and `retained_history` give the prefix and off-footprint frame at published states. `OrdinaryBFSPaperHistory.update_reads` identifies the actual indexed read regions in the same calls. |
| BFS:revised:accounting | `OrdinaryBFSMixedStepRecords.step_records` produces a successful metered transition with valid output and charge at most `4116*(1+P+C+Q+X+L+B+H)`, including both graph-index edits. `OrdinaryBFSPaperCuts.initialized_paper_cuts` charges the resulting history, with read and write locality at every cut. |
| BFS:revised:numbering_witness | `ArxivBFSNumberingLists.list_numbering_witness` applies to either child-block order for `k≥3`. `ArxivBFSNumberingFamily.one_parent_changes` and `shortest` identify the one changed parent and unchanged distances. |
| BFS:revised:level_access | `ArxivBFSInsertionGuard.started_level` and `new_head` show how the target level is read from the tail even when the destination is undiscovered. |

## Appendix correspondence

| Pseudocode | Indexed definitions exercised by the correctness and bound proofs |
| --- | --- |
| Register supplied arcs, run the FIFO and link its result | `OrdinaryBFSGraphHistory.buildInto`, `OrdinaryBFSInitializationCost.runMetered`, `linkMetered` and `initializeMetered`. |
| Edit the graph and dispatch | `OrdinaryBFSGraphEdit.edit`, `OrdinaryBFSMixedStepRecords.StepRecords`. |
| Insertion guard, child/candidate emission, scheduling and finish | `ArxivBFSInsertionGuard.start`, `OrdinaryBFSIndexedInsertionParent.parentIndexed`, `OrdinaryBFSIndexedEmission.emitIndexed`, `OrdinaryBFSIndexedInsertionScan.offerIndexed`, `OrdinaryBFSIndexedInsertionQueues.scheduleIndexed` and `rotateIndexed`, `OrdinaryBFSIndexedLevelExit.finishIndexed`, `OrdinaryBFSInsertionCost.insertMetered`. |
| Deletion prescan, two arms, level exit and reverse cleanup | `OrdinaryBFSMeteredPrescan.linkedMetered`, `OrdinaryBFSIndexedIncoming.predecessor`, `OrdinaryBFSMeteredOwner.meter`, `OrdinaryBFSBoundaryEdits.finishIndexed` and `sealIndexed`, `OrdinaryBFSDeletionCost.deleteMetered` and `cleanupMetered`. |
| Read and write footprints, publication and queries | `OrdinaryBFSPaperHistory.PaperHistory`, `OrdinaryBFSPaperCuts.paper_cut`, `OrdinaryBFSHistoryQueries.QueryReady`. |

## Original version and remaining release work

| Claim ID | Disposition |
| --- | --- |
| BFS:15 | Superseded. Explicit level assignments take constant work each. The corrected work theorem counts repetitions. |
| BFS:31 | Refuted for the parent/level-only affected set by the two-level numbering family above. |
| BFS:32 | Superseded. The current paper states its multiplicity-based bound and makes no unconditional `O(n+m)` bound per update. |
| BFS:33 | Superseded. Visit counts and the costs of skipped blocks and surrounding control are separated. |
| BFS:36 | Prototype-to-pseudocode conformance is a separate publication check. The Lean theorem is about the indexed mathematical pseudocode. |

The [ordinary acceptance receipt](evidence/r05-paper-cuts/receipt.json)
records a fresh build of the 503-module dependency closure, types and allowed
axioms of 1,243 ordinary BFS declarations, and an imported kernel replay on
Lean 4.35.0-rc3. All earlier roots and source hashes from the ordinary space
audit are retained, with `OrdinaryBFSPaperCuts` added to those roots.

The [ordinary replay workflow](../../../.github/workflows/bfs-ordinary-lean.yml)
rebuilds this closure under the same pinned compiler and compares the fresh
type and axiom output with the accepted receipt. Its source-only preflight is
`python -B bfs/formal/ordinary/replay.py --inputs-only`. GitHub execution and a
pinned public artifact remain publication checks.

The [two-paper round queue](../../PROOF_ROUND_QUEUE.md) tracks shared model
reconciliation, the LexBFS claims and the combined fresh kernel run. The open
LexBFS partition refinement question is contextual and carries no claimed
result.
