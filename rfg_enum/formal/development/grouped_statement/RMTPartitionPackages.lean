module
public import RMTPartitionModels
public import RationalPartitionIndexBridges

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem c_bare_component_bridge (bound : Nat) :
    cCountIndex bound cBareBlockCount = electionRationalCycleObservation (electionRMTLiteralBareBlockIndex bound) := by
  rw [c_count_index_bridge]
  funext observe
  apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation bound
  · exact election_rmt_sparse_ENTIRE_native_component_unique bound _
  · exact election_rmt_sparse_ENTIRE_literal_BARE_unique bound
  · exact election_rmt_sparse_ENTIRE_native_component_ordered bound _
  · exact election_rmt_sparse_ENTIRE_literal_BARE_ordered bound
  · exact election_rmt_sparse_ENTIRE_native_component_positive_keys bound _
  · exact election_rmt_sparse_ENTIRE_literal_BARE_positive_keys bound
  · exact election_rational_cycle_ENTIRE_clean_bounded bound _
  · exact election_rational_cycle_ENTIRE_clean_bounded bound _
  · intro profile within
    rw [election_rmt_sparse_ENTIRE_native_component_ALL_profile_getter,
      election_rmt_sparse_ENTIRE_literal_BARE_ALL_profile_getter]
    · rfl
    · intro first second same
      unfold cBareBlockCount
      rw [numeric_cycle_profile_weight_invariant first second same]

theorem c_partition_rmt_block_bridge (bound : Nat) : cPartitionRMTBlock bound =
    electionRationalCycleObservation (electionRMTNativeBlockIndexProducer bound) := by
  unfold cPartitionRMTBlock
  rw [c_bare_component_bridge, c_count_index_bridge, c_count_index_bridge,
    c_count_index_bridge, c_scale_bridge]
  change cAdd bound (([_ , _, _, _] : List ElectionRationalCycleTable).map electionRationalCycleObservation) = _
  rw [c_add_bridge]
  rfl

#print axioms c_partition_rmt_block_bridge
end ReducibleFlow.Statement
