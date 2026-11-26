# Corrected dynamic LexBFS claim reconciliation

The claim IDs refer to the corrected manuscript in the ignored paper folder.
The [completion ledger](../../COMPLETION_LEDGER.json) preserves the original
rows and records accepted evidence. All Lean names below are relative to
`DynamicLexBFS`. The [replay root](LexBFSAudit.lean) checks the principal
statements and the supporting results listed in its imports. The
[fresh-source replay](LEXBFS_REPLAY.md) has a separate receipt.

## Mathematical state and cost model

The graph is a Boolean directed adjacency relation on a finite registered
universe with an identified root. Rows in the representation enumerate
exactly the indicated arcs. Positions in the text start at one. Lean uses
one-based edit boundaries and zero-based list indices. The order enumerates
exactly the root-reachable vertices, with distinct entries. Unreached
vertices remain in the registered universe and in the fringe.

The costed algorithm uses bounded words and named dictionary requests.
`PaperRawEntryProgram` and `PaperWholeSpaceDispatch` describe the actual
registration and edit operations. The time model draws a uniform seed once
for a fixed input history, with a common logical history across seeds.
The input supplies indexed successor and predecessor rows. The theorem
uses `PaperGraphIndex.Model` and `PaperRowWordModel.Rep` to connect their
keys and values to the mathematical graph. `PaperInitializedDomainBounds.establish`
derives representation margins from the chosen word width and the finite
input and history sizes. The
[cost model](TIME_CLAUSES_MODEL.md) identifies the charged operations and
the finite seed law. Simultaneous space sums resident banks, live heap
records and workspace in the same execution across initializer, registration,
inactive and active calls. The initialized theorem uses aligned boundary
states on the same reference schedule.

| Definition or convention | Lean correspondence |
| --- | --- |
| `LEX:context:def:replay` | `Completion.RootedOrder`, `Execution.Valid`, `Partition.Front`, `History.step` and `Completion.finish_correct`. The root is selected first and the termination result gives exact reachable coverage. |
| `LEX:context:def:fourpoint`, `LEX:context:rem:conventions` | `Order.FourPoint` on the positions of the supplied order through `Relabel.graph`. `PaperReplayCharacterization.rooted_replay_iff_four_point` requires the graph boundary, root, uniqueness and coverage. `PaperBoundaryStatements.four_point_without_order_conventions` shows that the root-first and coverage conditions cannot be dropped. The checker comparison uses the expected bound of `PaperVerifierPaperClaim.candidate_check_and_recover` for a supplied valid order and a linear-size candidate certificate. |
| `LEX:context:def:ptree`, `LEX:context:remark-6` | `Size.initial`, `MemberLists.record` and `History.run` define the ordered event tree. `History.Equiv` preserves event kind, timestamp and structure while allowing permutations within member lists. `CertificateIntervals.stored_orders` gives the reachable-prefix leaf order. `PaperResidueUniqueness.single_residue` bounds the completed fringe by one cell and identifies its members with precisely the residue. |
| `LEX:context:def:fringe` | `History.cut` and `CertificateIndex.forest` give the time cut and the identity of climbed-to cells. `FringeExact.stored_fringe_exact` and `FringeProgram.recorded_correct_cost` give the group order and contents. |
| `LEX:context:def:slicetree` | `SelectionSlices.recorded_selection`, `PopSlice.stored_fragment` and `PaperProjection.projection_correct_words` link the selection cell, the marked fragment and its projected interval. `PaperConventionalSlice.recorded_conversion` converts that actual projection to the cited first-leaf-child presentation, preserves the label order, and charges at most `4 * Size.nodes h + 1` abstract calls and fixed-size node constructions. The [fresh 166 receipt](evidence/fresh_replay_166/receipt.json) checks the expanded full source closure. |
| `LEX:context:rem:newvertex`, `LEX:context:def:ut` | `PaperWholeSpaceRegister.registrations_return` describes isolated endpoint registration and its returned representation. `PaperTimeClausesModel.touched` uses the enlarged universe and the retained prefix to include both suffix and residue. |
| `LEX:context:remark-9` | `BoundaryLocal.event_nodes` bounds structural record changes. `BoundaryLocal.surgery_linear` gives a separate charge for member work. The indexed correction caller and its bank requests appear in the composed update. |
| `LEX:context:rem:inplace-scope`, `LEX:context:rem:ceiling` | `PaperInplaceScope.delete_shortcut` identifies the inverse edit. `PaperInplaceScope.linear_graph_measure` bounds both post-edit graph sizes by `2*n+1`. The endpoints are already registered, so the expected global call bound is linear in either direction. The `Writes` lower bound applies to each trace of direct writes to the one materialized order array. `PaperLocalConsequences.prefix_change_bound` proves the ceiling using optional inverse positions. `first_arc_deletion` and `first_arc_attains_ceiling` verify the path example. |

## Claims and verification routes

| Claim | Proof location and exact comparison |
| --- | --- |
| `LEX:lem:undirected` | `PaperProjection.component_concatenation` and `arbitrary_component_order` give the two directions and arbitrary component ordering for the symmetric graph. |
| `LEX:lem:levels` | `ActualDistances.distance_monotone`, `level_block` and `parent_distance` link shortest walks to the nondecreasing order, contiguous intervals and first-predecessor level. |
| `LEX:thm:replay` | `PaperReplayCharacterization.rooted_replay_iff_four_point` proves both directions in the actual registered universe, with a possible unreachable residue. |
| `LEX:prop:transp` | `TranspositionValidity.transposable_witness`, `not_equivalence` and `no_classification` give the witness and its obstruction to classification by equality of a cell identifier. |
| `LEX:lem:size`, `LEX:lem:events` | `Size.certificate_size_bound` counts nodes in the actual tree. `EventCharge.step_events` charges the events created at each pivot. `PaperBoundaryStatements.both_suffix_event_bounds` puts both recorded suffix bounds on the same complement of the prefix in the enlarged universe, with each graph's own out-degrees. |
| `LEX:lem:cells` | `LabelClasses.recorded_classes`, the interval and reachable-projection results in `CertificateIntervals`, `SelectionSlices.recorded_selection`, `PopSlice.stored_fragment` and `History.recover_prefix` give the label classes, leaf order, projected intervals, selection cell and recovered cut. The statement comparison uses the empty projected interval for empty and residue-only subtrees. |
| `LEX:prop:verify` | `PaperVerifierPaperClaim.candidate_check_and_recover` checks the actual candidate under a supplied replay-valid order and linear input-size promises. It includes the seed-independent decision, expected work and the order, fringe and projection recoveries. |
| `LEX:prop:proj` | `PaperProjection.projection_correct_words` constructs implicit intervals. `StarEnumeration.enumeration_correct_cost` and `StarCount.output_quadratic` cover materializing their members on the star family. |
| `LEX:prop:sep` | `SeparationGraphs.separation_witness` and `all_post_orders_differ` prove the pair of certificates and the separation after the same admissible deletion. |
| `LEX:lem:noop`, `LEX:extra:registration` | `PaperWholeSpaceInertEntry.execute_with_certificate`, `PaperWholeSpaceDispatch.step_with_agreement` and `PaperTimeClausesHistory.registration_mean` cover the guard, the returned state including registered endpoints, and costs in the fixed-input model. |
| `LEX:lem:oneevent`, `LEX:lem:correction`, `LEX:extra:correction_cost` | `History.run_prefix_equal` and `BoundaryClassified.recorded_cut_classified` isolate the prefix and the affected cell. `PaperWholeSpaceBoundaryAgreement.corrected_agrees` proves the correction agrees with the replay. `BoundaryLocal.surgery_linear` charges the member edits separately. |
| `LEX:lem:prefix`, `LEX:lem:aux` | `PrefixLevels.update_prefix_parents` and `update_prefix_levels` give the exact retained values. `PaperWholeSpaceActiveCall.begin_returns` connects the tree pre-step and stored replay. The settled view and head edit give the first retained parent, including the case of an old residue vertex with no parent. The first-hit and descending-cleanup results feed `PaperWholeSpaceTreeTail.execute_with_tree`, which returns the resumed tree and fields. The completion ledger records the five clauses individually. |
| `LEX:lem:fringe` | `CertificateIndex.certificate_walk_bound` instantiates the memoized visit bound on actual node IDs. `FringeProgram.recorded_correct_cost` adds ordered grouping. The active gathering and correction callers prepare the input and pass along the returned stores. `StarWalkCost.all_sizes_bounds` and `all_sizes_memoized_linear` compare the two walk charges on the family. |
| `LEX:thm:correct`, `LEX:extra:mixed_sequences` | `PaperWholeSpaceMean.initialized_correct_mean` uses the common initialized history and final representation. `PaperWholeSpaceTreeAgreement.replay_tree_agrees` and the active and inert agreement theorems anchor the certificate and BFS fields. |
| `LEX:thm:complexity`, `LEX:complexity:active`, `LEX:complexity:inert`, `LEX:complexity:blocks`, `LEX:complexity:global`, `LEX:complexity:probability` | `PaperTimeClausesModel.measure`, `CallTree` and `PaperTimeClausesHistory.registration_mean` give the per-call and block charges. The exact initialized theorem carries them alongside its full-history expected bound and `SpaceTree`. |
| `LEX:complexity:certificate_space`, `LEX:extra:reclamation`, `LEX:extra:setup`, `LEX:extra:initial_search` | `PaperWholeSpaceHistoryCalls.initialize_space`, `bank_tree_and_alignment`, `PaperWholeSpaceHistory.update_space_from_banks` and the initialized theorem cover overlapping storage and its release. `PaperWholeSpaceHistoryCalls.initialize_trace` includes initialization and continuation costs. |
| `LEX:extra:child_index`, `LEX:extra:cache` | `PaperChildWordCost.clients_mean`, `PaperTreeNodeWord.correct_mean` and `PaperTreeEdgeWord.correct_mean` give constant request bounds for the child and virtual-root operations. Deferred depth propagation is charged in the suffix traversal. The actual ascent, normalization and cache agreement proofs feed the same active dispatch. |
| `LEX:thm:instability`, `LEX:cor:inplace`, `LEX:extra:distance_witnesses` | `Instability.general_instability`, `sparse_family` and `single_arc` give the two graphs and the universal lower bound. `Writes.instability_writes` and `reverse_instability_writes` bound each direct-write trace. `PaperInstabilityWitnesses.distance_witnesses` proves both displayed orders and both exact distances. |
| `LEX:extra:component_updates` | `PaperComponentRebuild.rebuild_correct_mean` proves the expected linear rebuild on supplied component rows, and `PaperComponentPath.no_uniform_rebuild_bound` shows why rebuilds need a separate charge. Component discovery and registry costs are separate terms in the corrected manuscript. `PaperLocalConsequences.symmetric_edit` and `symmetric_after` identify the two-arc edit and its final symmetric graph. `PaperLocalConsequences.two_arc_mean` gives the sum of global call charges and explicit constant dispatch cost of that execution. Specializing `PaperTimeClausesHistory.run_mean` to the same schedule gives the sum of the two suffix measures, with the second measured on the intermediate state. |
| `LEX:extra:quadratic_partitions` | `PaperPartitionOutput.actual_witness` uses the actual intermediate partitions of a rooted star and gives the triangular number of member occurrences and the quadratic word count with headers. Its source-bound proof is in the [partition-output receipt](evidence/partitionoutput_02/result.json). |
| `LEX:extra:prefix_ceiling` | `PaperLocalConsequences.prefix_change_bound`, `first_arc_deletion` and `first_arc_attains_ceiling` cover the ceiling and its reachability-loss witness. The shortcut witnesses cover both distances at the two-vertex prefix. |
| `LEX:extra:deletion_split` | `PaperLocalConsequences.deletion_creates_proper_split` checks the changed recording in the actual live cell after the root pop. `PaperLabelChange.per_version_labels_change_after_deletion` checks the changed predecessor-position label and both valid orders on the five-vertex shortcut. |
| `LEX:conj:decremental` | Conjecture. The finite evidence and performance results have separate artifact checks. |

The ordinary BFS manuscript has its own
[claim reconciliation](../ordinary/PAPER_CLAIMS.md). Its 35 mathematical
claim rows in the combined ledger reference the independent fresh ordinary
BFS receipt and the exact statement map for the corrected paper.
