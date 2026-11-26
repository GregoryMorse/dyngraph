module
public import ElevenBareUnpointedModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Whole-word equality of the complete signed block, not only a
scalar degree specialization or a successful-getter premise. -/
theorem bare_block_index_native (bound : Nat) (positive : 0<bound) :
    (bareBlockTerms bound).total=
      electionRationalCycleObservation (electionRMTNativeBlockIndexProducer bound) := by
  exact (bare_block_terms_original bound positive).2.2.2.2.trans
    (funext (election_eleven_RMT_ENTIRE_actual_executed_BOTH_BARE_BLOCK_columns_JOIN_uncompressed_full_STATE_RMT_and_actual_fixed_UNIT_derivative
      bound positive false))

theorem bare_native_block_zero : cRMTBlock 0=cZero := by
  rw [c_rmt_block_bridge]
  funext observe
  change electionRationalCycleObservation (electionRMTNativeBlockIndexProducer 0) observe=
    electionRationalCycleObservation [] observe
  apply election_rational_cycle_ENTIRE_numeric_getters_complete_observation 0
  · exact election_rmt_sparse_ENTIRE_native_BLOCK_producer_unique 0
  · exact List.nodup_nil
  · exact election_rmt_sparse_ENTIRE_native_BLOCK_producer_ordered 0
  · intro entry absent;cases absent
  · exact election_rmt_sparse_ENTIRE_native_BLOCK_producer_positive_keys 0
  · intro entry absent;cases absent
  · exact election_rational_cycle_ENTIRE_clean_bounded 0 _
  · intro entry absent;cases absent
  · intro profile within
    rw [election_rmt_sparse_ENTIRE_native_BLOCK_producer_ALL_profile_getter,ite_eq_left within]
    change mkRat (electionRMTNumericOriginalBlockCount profile : Int) _=0
    rw [election_rmt_output_ENTIRE_zero_order_original_BLOCK_count_ZERO profile (Nat.eq_zero_of_le_zero within)]
    exact Rat.zero_mkRat _

theorem bare_complete_block_native : bareCompleteBlock=cRMTBlock := by
  funext bound
  cases bound with
  | zero=>exact bare_native_block_zero.symm
  | succ previous=>
    exact (bare_block_index_native (previous+1) (Nat.zero_lt_succ _)).trans (c_rmt_block_bridge (previous+1)).symm

/-- Convergence, full physical cycle counts, containing-order
compatibility and the one-pass fixed-point-free specialization all use
the SAME closed bare block producer. No count function is supplied. -/
theorem bare_unpointed_package : BareUnpointedSpecification := by
  refine ⟨bare_block_package,?_⟩
  rw [bare_complete_block_native]
  exact block_tree_native_package

end ReducibleFlow.Statement
