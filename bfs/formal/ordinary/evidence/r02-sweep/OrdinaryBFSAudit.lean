module
public import OrdinaryBFSInitialize
public import OrdinaryBFSInsertionWindow
public import OrdinaryBFSChildBlock
public import OrdinaryBFSDeletionPrescan
public import OrdinaryBFSInsertionScan

@[expose] public section

set_option format.width 160
#check @DynamicLexBFS.ArxivBFSBridge.lex_three_point
#print axioms DynamicLexBFS.ArxivBFSBridge.lex_three_point
#check @DynamicLexBFS.ArxivBFSBridge.lex_to_bfs
#print axioms DynamicLexBFS.ArxivBFSBridge.lex_to_bfs
#check @DynamicLexBFS.ArxivBFSBridge.first_edges
#print axioms DynamicLexBFS.ArxivBFSBridge.first_edges
#check @DynamicLexBFS.ArxivBFSBridge.first_outside
#print axioms DynamicLexBFS.ArxivBFSBridge.first_outside
#check @DynamicLexBFS.ArxivBFSBridge.lex_view
#print axioms DynamicLexBFS.ArxivBFSBridge.lex_view
#check @DynamicLexBFS.ArxivBFSBridge.edge_relaxation
#print axioms DynamicLexBFS.ArxivBFSBridge.edge_relaxation
#check @DynamicLexBFS.ArxivBFSBridge.parent_decreases
#print axioms DynamicLexBFS.ArxivBFSBridge.parent_decreases
#check @DynamicLexBFS.ArxivBFSBridge.zero_only_root
#print axioms DynamicLexBFS.ArxivBFSBridge.zero_only_root
#check @DynamicLexBFS.ArxivBFSBridge.parent_chain
#print axioms DynamicLexBFS.ArxivBFSBridge.parent_chain
#check @DynamicLexBFS.ArxivBFSBridge.level_blocks
#print axioms DynamicLexBFS.ArxivBFSBridge.level_blocks
#check @DynamicLexBFS.ArxivBFSBridge.no_skipping_edge
#print axioms DynamicLexBFS.ArxivBFSBridge.no_skipping_edge
#check @DynamicLexBFS.ArxivBFSBridge.parent_minimal
#print axioms DynamicLexBFS.ArxivBFSBridge.parent_minimal
#check @DynamicLexBFS.ArxivBFSBridge.static_view
#print axioms DynamicLexBFS.ArxivBFSBridge.static_view
#check @DynamicLexBFS.ArxivBFSBridge.nonunique_parent_choices
#print axioms DynamicLexBFS.ArxivBFSBridge.nonunique_parent_choices
#check @DynamicLexBFS.ArxivBFSMonotonic.walk_mono
#print axioms DynamicLexBFS.ArxivBFSMonotonic.walk_mono
#check @DynamicLexBFS.ArxivBFSMonotonic.reach_mono
#print axioms DynamicLexBFS.ArxivBFSMonotonic.reach_mono
#check @DynamicLexBFS.ArxivBFSMonotonic.insert_includes
#print axioms DynamicLexBFS.ArxivBFSMonotonic.insert_includes
#check @DynamicLexBFS.ArxivBFSMonotonic.delete_included
#print axioms DynamicLexBFS.ArxivBFSMonotonic.delete_included
#check @DynamicLexBFS.ArxivBFSMonotonic.insertion_reach
#print axioms DynamicLexBFS.ArxivBFSMonotonic.insertion_reach
#check @DynamicLexBFS.ArxivBFSMonotonic.deletion_reach
#print axioms DynamicLexBFS.ArxivBFSMonotonic.deletion_reach
#check @DynamicLexBFS.ArxivBFSMonotonic.common_distance_le
#print axioms DynamicLexBFS.ArxivBFSMonotonic.common_distance_le
#check @DynamicLexBFS.ArxivBFSMonotonic.insertion_distances
#print axioms DynamicLexBFS.ArxivBFSMonotonic.insertion_distances
#check @DynamicLexBFS.ArxivBFSMonotonic.deletion_distances
#print axioms DynamicLexBFS.ArxivBFSMonotonic.deletion_distances
#check @DynamicLexBFS.ArxivBFSNonTreeDeletion.delete_edge_preserved
#print axioms DynamicLexBFS.ArxivBFSNonTreeDeletion.delete_edge_preserved
#check @DynamicLexBFS.ArxivBFSNonTreeDeletion.find_preserved
#print axioms DynamicLexBFS.ArxivBFSNonTreeDeletion.find_preserved
#check @DynamicLexBFS.ArxivBFSNonTreeDeletion.first_unchanged
#print axioms DynamicLexBFS.ArxivBFSNonTreeDeletion.first_unchanged
#check @DynamicLexBFS.ArxivBFSNonTreeDeletion.parent_edges_retained
#print axioms DynamicLexBFS.ArxivBFSNonTreeDeletion.parent_edges_retained
#check @DynamicLexBFS.ArxivBFSNonTreeDeletion.parent_walk_survives
#print axioms DynamicLexBFS.ArxivBFSNonTreeDeletion.parent_walk_survives
#check @DynamicLexBFS.ArxivBFSNonTreeDeletion.reach_unchanged
#print axioms DynamicLexBFS.ArxivBFSNonTreeDeletion.reach_unchanged
#check @DynamicLexBFS.ArxivBFSNonTreeDeletion.shortest_unchanged
#print axioms DynamicLexBFS.ArxivBFSNonTreeDeletion.shortest_unchanged
#check @DynamicLexBFS.ArxivBFSNonTreeDeletion.deleted_edge_identified
#print axioms DynamicLexBFS.ArxivBFSNonTreeDeletion.deleted_edge_identified
#check @DynamicLexBFS.ArxivBFSNonTreeDeletion.find_prefix
#print axioms DynamicLexBFS.ArxivBFSNonTreeDeletion.find_prefix
#check @DynamicLexBFS.ArxivBFSNonTreeDeletion.find_at
#print axioms DynamicLexBFS.ArxivBFSNonTreeDeletion.find_at
#check @DynamicLexBFS.ArxivBFSNonTreeDeletion.prefix_witness
#print axioms DynamicLexBFS.ArxivBFSNonTreeDeletion.prefix_witness
#check @DynamicLexBFS.ArxivBFSNonTreeDeletion.three_point_unchanged
#print axioms DynamicLexBFS.ArxivBFSNonTreeDeletion.three_point_unchanged
#check @DynamicLexBFS.ArxivBFSNonTreeDeletion.delete_nontree_correct
#print axioms DynamicLexBFS.ArxivBFSNonTreeDeletion.delete_nontree_correct
#check @DynamicLexBFS.ArxivBFSInsertionGuard.new_head
#print axioms DynamicLexBFS.ArxivBFSInsertionGuard.new_head
#check @DynamicLexBFS.ArxivBFSInsertionGuard.started_level
#print axioms DynamicLexBFS.ArxivBFSInsertionGuard.started_level
#check @DynamicLexBFS.ArxivBFSInsertionGuard.old_expression_agrees
#print axioms DynamicLexBFS.ArxivBFSInsertionGuard.old_expression_agrees
#check @DynamicLexBFS.ArxivBFSInsertionGuard.no_missing
#print axioms DynamicLexBFS.ArxivBFSInsertionGuard.no_missing
#check @DynamicLexBFS.ArxivBFSUnreachableInsertion.edge_same
#print axioms DynamicLexBFS.ArxivBFSUnreachableInsertion.edge_same
#check @DynamicLexBFS.ArxivBFSUnreachableInsertion.reach_back
#print axioms DynamicLexBFS.ArxivBFSUnreachableInsertion.reach_back
#check @DynamicLexBFS.ArxivBFSUnreachableInsertion.walk_back
#print axioms DynamicLexBFS.ArxivBFSUnreachableInsertion.walk_back
#check @DynamicLexBFS.ArxivBFSUnreachableInsertion.find_same
#print axioms DynamicLexBFS.ArxivBFSUnreachableInsertion.find_same
#check @DynamicLexBFS.ArxivBFSUnreachableInsertion.first_same
#print axioms DynamicLexBFS.ArxivBFSUnreachableInsertion.first_same
#check @DynamicLexBFS.ArxivBFSUnreachableInsertion.insertion_correct
#print axioms DynamicLexBFS.ArxivBFSUnreachableInsertion.insertion_correct
#check @DynamicLexBFS.ArxivBFSUnreachableInsertion.first_return_correct
#print axioms DynamicLexBFS.ArxivBFSUnreachableInsertion.first_return_correct
#check @DynamicLexBFS.ArxivBFSUnchangedInsertion.changed_edge
#print axioms DynamicLexBFS.ArxivBFSUnchangedInsertion.changed_edge
#check @DynamicLexBFS.ArxivBFSUnchangedInsertion.miss_old
#print axioms DynamicLexBFS.ArxivBFSUnchangedInsertion.miss_old
#check @DynamicLexBFS.ArxivBFSUnchangedInsertion.position_at_idx
#print axioms DynamicLexBFS.ArxivBFSUnchangedInsertion.position_at_idx
#check @DynamicLexBFS.ArxivBFSUnchangedInsertion.find_insert_first
#print axioms DynamicLexBFS.ArxivBFSUnchangedInsertion.find_insert_first
#check @DynamicLexBFS.ArxivBFSUnchangedInsertion.first_unchanged
#print axioms DynamicLexBFS.ArxivBFSUnchangedInsertion.first_unchanged
#check @DynamicLexBFS.ArxivBFSUnchangedInsertion.three_point
#print axioms DynamicLexBFS.ArxivBFSUnchangedInsertion.three_point
#check @DynamicLexBFS.ArxivBFSUnchangedInsertion.relaxation
#print axioms DynamicLexBFS.ArxivBFSUnchangedInsertion.relaxation
#check @DynamicLexBFS.ArxivBFSUnchangedInsertion.reach_inside
#print axioms DynamicLexBFS.ArxivBFSUnchangedInsertion.reach_inside
#check @DynamicLexBFS.ArxivBFSUnchangedInsertion.walk_lower
#print axioms DynamicLexBFS.ArxivBFSUnchangedInsertion.walk_lower
#check @DynamicLexBFS.ArxivBFSUnchangedInsertion.insertion_correct
#print axioms DynamicLexBFS.ArxivBFSUnchangedInsertion.insertion_correct
#check @DynamicLexBFS.ArxivBFSUnchangedInsertion.guard_conditions
#print axioms DynamicLexBFS.ArxivBFSUnchangedInsertion.guard_conditions
#check @DynamicLexBFS.ArxivBFSUnchangedInsertion.unchanged_correct
#print axioms DynamicLexBFS.ArxivBFSUnchangedInsertion.unchanged_correct
#check @DynamicLexBFS.OrdinaryBFSState.materialize_valid
#print axioms DynamicLexBFS.OrdinaryBFSState.materialize_valid
#check @DynamicLexBFS.OrdinaryBFSState.initial_view
#print axioms DynamicLexBFS.OrdinaryBFSState.initial_view
#check @DynamicLexBFS.OrdinaryBFSState.at_index
#print axioms DynamicLexBFS.OrdinaryBFSState.at_index
#check @DynamicLexBFS.OrdinaryBFSState.inverse
#print axioms DynamicLexBFS.OrdinaryBFSState.inverse
#check @DynamicLexBFS.OrdinaryBFSState.level_end
#print axioms DynamicLexBFS.OrdinaryBFSState.level_end
#check @DynamicLexBFS.OrdinaryBFSState.earlier_parent
#print axioms DynamicLexBFS.OrdinaryBFSState.earlier_parent
#check @DynamicLexBFS.OrdinaryBFSState.earliest_le
#print axioms DynamicLexBFS.OrdinaryBFSState.earliest_le
#check @DynamicLexBFS.OrdinaryBFSState.parent_order
#print axioms DynamicLexBFS.OrdinaryBFSState.parent_order
#check @DynamicLexBFS.OrdinaryBFSState.delete_non_tree
#print axioms DynamicLexBFS.OrdinaryBFSState.delete_non_tree
#check @DynamicLexBFS.OrdinaryBFSState.insert_unchanged
#print axioms DynamicLexBFS.OrdinaryBFSState.insert_unchanged
#check @DynamicLexBFS.OrdinaryBFSQueue.seen
#print axioms DynamicLexBFS.OrdinaryBFSQueue.seen
#check @DynamicLexBFS.OrdinaryBFSQueue.seed_stored
#print axioms DynamicLexBFS.OrdinaryBFSQueue.seed_stored
#check @DynamicLexBFS.OrdinaryBFSQueue.push_stored
#print axioms DynamicLexBFS.OrdinaryBFSQueue.push_stored
#check @DynamicLexBFS.OrdinaryBFSQueue.scan_spec
#print axioms DynamicLexBFS.OrdinaryBFSQueue.scan_spec
#check @DynamicLexBFS.OrdinaryBFSQueueInvariant.head_mem
#print axioms DynamicLexBFS.OrdinaryBFSQueueInvariant.head_mem
#check @DynamicLexBFS.OrdinaryBFSQueueInvariant.prefix_pos
#print axioms DynamicLexBFS.OrdinaryBFSQueueInvariant.prefix_pos
#check @DynamicLexBFS.OrdinaryBFSQueueInvariant.suffix_pos
#print axioms DynamicLexBFS.OrdinaryBFSQueueInvariant.suffix_pos
#check @DynamicLexBFS.OrdinaryBFSQueueInvariant.head_pos
#print axioms DynamicLexBFS.OrdinaryBFSQueueInvariant.head_pos
#check @DynamicLexBFS.OrdinaryBFSQueueInvariant.sorted_indices
#print axioms DynamicLexBFS.OrdinaryBFSQueueInvariant.sorted_indices
#check @DynamicLexBFS.OrdinaryBFSQueueInvariant.seed_frontier
#print axioms DynamicLexBFS.OrdinaryBFSQueueInvariant.seed_frontier
#check @DynamicLexBFS.OrdinaryBFSQueueInvariant.step_triple
#print axioms DynamicLexBFS.OrdinaryBFSQueueInvariant.step_triple
#check @DynamicLexBFS.OrdinaryBFSQueueInvariant.step_frontier
#print axioms DynamicLexBFS.OrdinaryBFSQueueInvariant.step_frontier
#check @DynamicLexBFS.OrdinaryBFSInitialize.finished
#print axioms DynamicLexBFS.OrdinaryBFSInitialize.finished
#check @DynamicLexBFS.OrdinaryBFSInitialize.run_spec
#print axioms DynamicLexBFS.OrdinaryBFSInitialize.run_spec
#check @DynamicLexBFS.OrdinaryBFSInitialize.initialize_correct
#print axioms DynamicLexBFS.OrdinaryBFSInitialize.initialize_correct
#check @DynamicLexBFS.OrdinaryBFSInsertionWindow.end_exists
#print axioms DynamicLexBFS.OrdinaryBFSInsertionWindow.end_exists
#check @DynamicLexBFS.OrdinaryBFSInsertionWindow.parent_window
#print axioms DynamicLexBFS.OrdinaryBFSInsertionWindow.parent_window
#check @DynamicLexBFS.OrdinaryBFSInsertionWindow.active_window
#print axioms DynamicLexBFS.OrdinaryBFSInsertionWindow.active_window
#check @DynamicLexBFS.OrdinaryBFSInsertionWindow.guard_defined
#print axioms DynamicLexBFS.OrdinaryBFSInsertionWindow.guard_defined
#check @DynamicLexBFS.OrdinaryBFSChildBlock.parent_between
#print axioms DynamicLexBFS.OrdinaryBFSChildBlock.parent_between
#check @DynamicLexBFS.OrdinaryBFSChildBlock.child_interval
#print axioms DynamicLexBFS.OrdinaryBFSChildBlock.child_interval
#check @DynamicLexBFS.OrdinaryBFSDeletionPrescan.root_outside
#print axioms DynamicLexBFS.OrdinaryBFSDeletionPrescan.root_outside
#check @DynamicLexBFS.OrdinaryBFSDeletionPrescan.edge_of_parent
#print axioms DynamicLexBFS.OrdinaryBFSDeletionPrescan.edge_of_parent
#check @DynamicLexBFS.OrdinaryBFSDeletionPrescan.outside_walk
#print axioms DynamicLexBFS.OrdinaryBFSDeletionPrescan.outside_walk
#check @DynamicLexBFS.OrdinaryBFSDeletionPrescan.outside_shortest
#print axioms DynamicLexBFS.OrdinaryBFSDeletionPrescan.outside_shortest
#check @DynamicLexBFS.OrdinaryBFSDeletionPrescan.first_crossing
#print axioms DynamicLexBFS.OrdinaryBFSDeletionPrescan.first_crossing
#check @DynamicLexBFS.OrdinaryBFSDeletionPrescan.predecessor_scan_complete
#print axioms DynamicLexBFS.OrdinaryBFSDeletionPrescan.predecessor_scan_complete
#check @DynamicLexBFS.OrdinaryBFSDeletionPrescan.root_edge_is_parent
#print axioms DynamicLexBFS.OrdinaryBFSDeletionPrescan.root_edge_is_parent
#check @DynamicLexBFS.OrdinaryBFSDeletionPrescan.admitted_candidate
#print axioms DynamicLexBFS.OrdinaryBFSDeletionPrescan.admitted_candidate
#check @DynamicLexBFS.OrdinaryBFSNumberingSweep.base_inverse
#print axioms DynamicLexBFS.OrdinaryBFSNumberingSweep.base_inverse
#check @DynamicLexBFS.OrdinaryBFSNumberingSweep.begin_prefix
#print axioms DynamicLexBFS.OrdinaryBFSNumberingSweep.begin_prefix
#check @DynamicLexBFS.OrdinaryBFSNumberingSweep.place_prefix
#print axioms DynamicLexBFS.OrdinaryBFSNumberingSweep.place_prefix
#check @DynamicLexBFS.OrdinaryBFSNumberingSweep.emit_prefix
#print axioms DynamicLexBFS.OrdinaryBFSNumberingSweep.emit_prefix
#check @DynamicLexBFS.OrdinaryBFSNumberingSweep.live_done
#print axioms DynamicLexBFS.OrdinaryBFSNumberingSweep.live_done
#check @DynamicLexBFS.OrdinaryBFSNumberingSweep.live_unwritten
#print axioms DynamicLexBFS.OrdinaryBFSNumberingSweep.live_unwritten
#check @DynamicLexBFS.OrdinaryBFSNumberingSweep.numbered_in_prefix
#print axioms DynamicLexBFS.OrdinaryBFSNumberingSweep.numbered_in_prefix
#check @DynamicLexBFS.OrdinaryBFSNumberingSweep.stale_or_after_last_write
#print axioms DynamicLexBFS.OrdinaryBFSNumberingSweep.stale_or_after_last_write
#check @DynamicLexBFS.OrdinaryBFSNumberingSweep.emit_aligned
#print axioms DynamicLexBFS.OrdinaryBFSNumberingSweep.emit_aligned
#check @DynamicLexBFS.OrdinaryBFSInsertionQueues.start_marked
#print axioms DynamicLexBFS.OrdinaryBFSInsertionQueues.start_marked
#check @DynamicLexBFS.OrdinaryBFSInsertionQueues.rotate_marked
#print axioms DynamicLexBFS.OrdinaryBFSInsertionQueues.rotate_marked
#check @DynamicLexBFS.OrdinaryBFSInsertionQueues.schedule_marks
#print axioms DynamicLexBFS.OrdinaryBFSInsertionQueues.schedule_marks
#check @DynamicLexBFS.OrdinaryBFSInsertionQueues.schedule_preserves
#print axioms DynamicLexBFS.OrdinaryBFSInsertionQueues.schedule_preserves
#check @DynamicLexBFS.OrdinaryBFSInsertionQueues.monitor_enables_next
#print axioms DynamicLexBFS.OrdinaryBFSInsertionQueues.monitor_enables_next
#check @DynamicLexBFS.OrdinaryBFSInsertionQueues.offer_repeated
#print axioms DynamicLexBFS.OrdinaryBFSInsertionQueues.offer_repeated
#check @DynamicLexBFS.OrdinaryBFSInsertionQueues.offer_preserves
#print axioms DynamicLexBFS.OrdinaryBFSInsertionQueues.offer_preserves
#check @DynamicLexBFS.OrdinaryBFSInsertionQueues.choose_after_write
#print axioms DynamicLexBFS.OrdinaryBFSInsertionQueues.choose_after_write
#check @DynamicLexBFS.OrdinaryBFSInsertionScan.offer_defined
#print axioms DynamicLexBFS.OrdinaryBFSInsertionScan.offer_defined
#check @DynamicLexBFS.OrdinaryBFSInsertionScan.scan_correct
#print axioms DynamicLexBFS.OrdinaryBFSInsertionScan.scan_correct
