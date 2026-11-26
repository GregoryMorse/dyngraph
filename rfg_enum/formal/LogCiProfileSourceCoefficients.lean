module
public import LogCiProfileDivisorExports

@[expose] public section

/-! Full literal native log-divisor coefficient equals the complete typed
profile quotient sum; source order/filter/scalar and impossible zeros kept. -/
namespace ReducibleFlow.Formal

noncomputable def logCiProfileDivisorCoefficient (series : GgfProfileSeries) (n : Nat) (output : CyclePartition n) : Int := by
  classical
  exact IntPrefixSum n (fun index => if n % (index + 1) = 0 then
    logCiProfileDivisorValue series n (index + 1) output (Nat.zero_lt_succ index)
      (mobiusSource (index + 1) * (nativeFactorialDilationFactor n (index + 1) : Int)) else 0)

theorem log_ci_source_whole_profile_divisor_coefficient (series : GgfProfileSeries) (bound n : Nat)
    (bounded : n < bound) (output : CyclePartition n) :
    logCiSourceCoefficient (ggfProfileLevels series bound) n
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output)) = logCiProfileDivisorCoefficient series n output := by
  classical
  rw [log_ci_source_complete_normalized_divisor_coefficient]
  unfold logCiProfileDivisorCoefficient
  apply int_prefix_sum_congr
  intro index within
  by_cases divides : n % (index + 1) = 0
  · rw [ite_eq_left divides, ite_eq_left divides,
      ggf_profile_levels_getter series bound (n / (index + 1)) (by have quotient := Nat.div_le_self n (index + 1); omega)]
    exact log_ci_profile_table_complete_divisor_export series n (index + 1) output (Nat.zero_lt_succ index) _
  · rw [ite_eq_right divides, ite_eq_right divides]

theorem log_ci_source_whole_unsupported_output (series : GgfProfileSeries) (bound n : Nat)
    (bounded : n < bound) (key : List Nat)
    (unsupported : ∀ output : CyclePartition n,
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output) ≠ key) :
    logCiSourceCoefficient (ggfProfileLevels series bound) n key = 0 := by
  classical
  rw [log_ci_source_complete_normalized_divisor_coefficient]
  have zero : IntPrefixSum n (fun _ => (0 : Int)) = 0 := by
    unfold IntPrefixSum
    exact sum_map_zero_integer _
  refine Eq.trans ?_ zero
  apply int_prefix_sum_congr
  intro index within
  by_cases divides : n % (index + 1) = 0
  · rw [ite_eq_left divides,
      ggf_profile_levels_getter series bound (n / (index + 1)) (by have quotient := Nat.div_le_self n (index + 1); omega)]
    exact log_ci_profile_table_unsupported_output series n (index + 1) (Nat.zero_lt_succ index)
      (Nat.dvd_of_mod_eq_zero divides) key unsupported _
  · rw [ite_eq_right divides]

theorem log_ci_profile_divisor_coefficient_full_profile_support (series : GgfProfileSeries) (n : Nat)
    (output : CyclePartition n) : logCiProfileDivisorCoefficient series n output =
      IntPrefixSum n (fun index => logCiProfileDivisorValue series n (index + 1) output (Nat.zero_lt_succ index)
        (mobiusSource (index + 1) * (nativeFactorialDilationFactor n (index + 1) : Int))) := by
  classical
  unfold logCiProfileDivisorCoefficient
  apply int_prefix_sum_congr
  intro index _
  by_cases divides : n % (index + 1) = 0
  · rw [ite_eq_left divides]
  · rw [ite_eq_right divides]
    unfold logCiProfileDivisorValue
    have absent : ¬NumericCycleProfileDivisible (cyclePartitionNumericProfile n output) (index + 1) := by
      intro supported
      have actual := log_ci_divisible_profile_weight_divides (cyclePartitionNumericProfile n output)
        (index + 1) (Nat.zero_lt_succ index) supported
      rw [cycle_partition_numeric_profile_weight] at actual
      exact divides (Nat.mod_eq_zero_of_dvd actual)
    rw [dite_eq_right absent]

end ReducibleFlow.Formal

