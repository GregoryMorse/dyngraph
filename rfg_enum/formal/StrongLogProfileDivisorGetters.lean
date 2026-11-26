module
public import LogCiStrongProfileInvariance
public import StrongLogCiDivisorInterface

@[expose] public section

/-! Genuine native log selectors identified with the complete actual
primitive graph coefficient/profile quotient divisor sum. Final Strong
cardinality still requires the remaining full profile Mobius inversion. -/
namespace ReducibleFlow.Formal

theorem strong_log_ci_source_whole_profile_divisor_getter (loops : Bool) (bound n : Nat)
    (bounded : n + 1 < bound + 1) (output : CyclePartition (n + 1)) :
    ggfDictionaryLookup ((strongLogCiSource loops bound).getD (n + 1) [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n + 1) output)) =
      IntPrefixSum (n + 1) (fun index => logCiRawProfileDivisorTerm loops
        (cyclePartitionNumericProfile (n + 1) output) (index + 1) (Nat.zero_lt_succ index)
        (mobiusSource (index + 1) * (nativeFactorialDilationFactor (n + 1) (index + 1) : Int))) := by
  rw [strong_log_ci_source_actual_primitive_divisor_getter loops bound n bounded,
    log_ci_source_whole_profile_divisor_coefficient (rawStrongSingleOrbitProfileSeries loops) (bound + 1) (n + 1) bounded output,
    log_ci_profile_divisor_coefficient_full_profile_support]
  apply int_prefix_sum_congr
  intro index _
  exact log_ci_actual_profile_divisor_value loops (n + 1) (index + 1) output (Nat.zero_lt_succ index) _

theorem strong_log_ci_source_whole_unsupported_key_zero (loops : Bool) (bound n : Nat)
    (bounded : n + 1 < bound + 1) (key : List Nat)
    (unsupported : ∀ output : CyclePartition (n + 1),
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n + 1) output) ≠ key) :
    ggfDictionaryLookup ((strongLogCiSource loops bound).getD (n + 1) []) key = 0 := by
  rw [strong_log_ci_source_actual_primitive_divisor_getter loops bound n bounded]
  exact log_ci_source_whole_unsupported_output (rawStrongSingleOrbitProfileSeries loops)
    (bound + 1) (n + 1) bounded key unsupported

theorem strong_log_ci_source_empty_native_getter (loops : Bool) (bound : Nat) (key : List Nat) :
    ggfDictionaryLookup ((strongLogCiSource loops bound).getD 0 []) key = 0 := by
  rw [strong_log_ci_source_zero_row, ggf_dictionary_lookup_model _ key (by simp)]
  unfold weightedTableLookup weightedTableObservation
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.zero_mul, Int.zero_add]

end ReducibleFlow.Formal

