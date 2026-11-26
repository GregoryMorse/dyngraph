module
public import StrongPrimitivePeriodCoefficients
public import LogCiDilationComposition

@[expose] public section

/-! Complete Mobius inversion of the ACTUAL graph-class period kernel.
Every nested divisor is reindexed; all source divisions are exact. -/
namespace ReducibleFlow.Formal

theorem native_factorial_dilation_divisor_composition (n d e : Nat) (nPositive : 0 < n)
    (dPositive : 0 < d) (ePositive : 0 < e) (divides : d * e ∣ n) :
    nativeFactorialDilationFactor n d * nativeFactorialDilationFactor (n / d) e =
      nativeFactorialDilationFactor n (d * e) := by
  have mPositive := mobius_trial_division_positive n (d * e) nPositive divides
  have scale := Nat.mul_div_cancel' divides
  have quotient : n / d = e * (n / (d * e)) := by
    calc
      n / d = ((d * e) * (n / (d * e))) / d := congrArg (fun value => value / d) scale.symm
      _ = e * (n / (d * e)) := by rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ dPositive]
  have combined := native_factorial_dilation_composition d e (n / (d * e)) dPositive ePositive mPositive
  rw [scale, ← quotient] at combined
  exact combined

theorem actual_strong_period_kernel_composition (loops : Bool) (profile : NumericCycleProfile)
    (positive : 0 < numericCycleProfileWeight profile) (d e : Nat) (dPositive : 0 < d) (ePositive : 0 < e)
    (dDivides : NumericCycleProfileDivisible profile d) :
    (nativeFactorialDilationFactor (numericCycleProfileWeight profile) d : Int) *
      strongProfilePeriodTerm loops (numericCycleProfileQuotient profile d dPositive) e ePositive =
      strongProfilePeriodTerm loops profile (d * e) (Nat.mul_pos dPositive ePositive) := by
  classical
  unfold strongProfilePeriodTerm
  by_cases eDivides : NumericCycleProfileDivisible (numericCycleProfileQuotient profile d dPositive) e
  · have combined := (log_ci_profile_quotient_divisibility_composition profile d e dPositive ePositive).mpr ⟨dDivides, eDivides⟩
    rw [ite_eq_left eDivides, ite_eq_left combined,
      actual_strong_class_coefficient_inventory_invariant loops _ _
        (log_ci_profile_quotient_composition profile d e dPositive ePositive),
      log_ci_divisible_quotient_weight profile d dPositive dDivides, ← Int.mul_assoc, ← Int.natCast_mul,
      native_factorial_dilation_divisor_composition _ d e positive dPositive ePositive
        (log_ci_divisible_profile_weight_divides profile (d * e) (Nat.mul_pos dPositive ePositive) combined)]
  · have absent : ¬NumericCycleProfileDivisible profile (d * e) :=
      fun present => eDivides ((log_ci_profile_quotient_divisibility_composition profile d e dPositive ePositive).mp present).2
    rw [ite_eq_right eDivides, ite_eq_right absent, Int.mul_zero]

theorem actual_raw_strong_log_divisor_row (loops : Bool) (profile : NumericCycleProfile)
    (positive : 0 < numericCycleProfileWeight profile) (d : Nat) (dPositive : 0 < d) :
    logCiRawProfileDivisorTerm loops profile d dPositive
      (mobiusSource d * (nativeFactorialDilationFactor (numericCycleProfileWeight profile) d : Int)) =
      -IntPrefixSum (numericCycleProfileWeight profile / d) (fun index => mobiusSource d *
        strongProfilePeriodTerm loops profile (d * (index + 1)) (Nat.mul_pos dPositive (Nat.zero_lt_succ index))) := by
  classical
  unfold logCiRawProfileDivisorTerm
  by_cases divides : NumericCycleProfileDivisible profile d
  · rw [ite_eq_left divides]
    have quotientPositive : 0 < numericCycleProfileWeight (numericCycleProfileQuotient profile d dPositive) := by
      rw [log_ci_divisible_quotient_weight profile d dPositive divides]
      exact mobius_trial_division_positive _ d positive (log_ci_divisible_profile_weight_divides profile d dPositive divides)
    rw [raw_strong_actual_complete_period_coefficient loops _ quotientPositive,
      log_ci_divisible_quotient_weight profile d dPositive divides, Int.mul_neg, ← int_prefix_sum_mul_left]
    apply congrArg Int.neg
    apply int_prefix_sum_congr
    intro index _
    rw [Int.mul_assoc, actual_strong_period_kernel_composition loops profile positive d (index + 1)
      dPositive (Nat.zero_lt_succ index) divides]
  · rw [ite_eq_right divides]
    have rows : ∀ index, index < numericCycleProfileWeight profile / d →
        mobiusSource d * strongProfilePeriodTerm loops profile (d * (index + 1))
          (Nat.mul_pos dPositive (Nat.zero_lt_succ index)) = 0 := by
      intro index _
      have absent : ¬NumericCycleProfileDivisible profile (d * (index + 1)) :=
        fun present => divides ((log_ci_profile_quotient_divisibility_composition profile d (index + 1)
          dPositive (Nat.zero_lt_succ index)).mp present).1
      unfold strongProfilePeriodTerm
      rw [ite_eq_right absent, Int.mul_zero]
    have zero := (int_prefix_sum_congr (numericCycleProfileWeight profile / d) _ (fun _ => 0) rows).trans
      (show IntPrefixSum (numericCycleProfileWeight profile / d) (fun _ => (0 : Int)) = 0 by
        unfold IntPrefixSum; exact sum_map_zero_integer _)
    rw [zero, Int.neg_zero]

noncomputable def strongProfilePeriodValue (loops : Bool) (profile : NumericCycleProfile) (d : Nat) : Int := by
  classical
  exact if positive : 0 < d then strongProfilePeriodTerm loops profile d positive else 0

theorem strong_actual_period_value_unit (loops : Bool) (profile : NumericCycleProfile) :
    strongProfilePeriodValue loops profile 1 = actualStrongClassCoefficient loops profile := by
  classical
  unfold strongProfilePeriodValue
  rw [dite_eq_left (show 0 < (1 : Nat) by omega)]
  unfold strongProfilePeriodTerm
  have divides : NumericCycleProfileDivisible profile 1 := fun _ _ => Nat.one_dvd _
  rw [ite_eq_left divides]
  have unit : nativeFactorialDilationFactor (numericCycleProfileWeight profile) 1 = 1 := by
    unfold nativeFactorialDilationFactor
    simp only [Nat.div_one]
    rw [Nat.div_self (factorial_positive _)]
  rw [unit, Int.natCast_one, Int.one_mul,
    actual_strong_class_coefficient_inventory_invariant loops _ _ (log_ci_profile_quotient_unit_inventory profile)]

theorem actual_strong_whole_profile_mobius_inversion (loops : Bool) (profile : NumericCycleProfile)
    (positive : 0 < numericCycleProfileWeight profile) :
    IntPrefixSum (numericCycleProfileWeight profile) (fun index => logCiRawProfileDivisorTerm loops profile
      (index + 1) (Nat.zero_lt_succ index)
      (mobiusSource (index + 1) * (nativeFactorialDilationFactor (numericCycleProfileWeight profile) (index + 1) : Int))) =
      -actualStrongClassCoefficient loops profile := by
  classical
  have rows := int_prefix_sum_congr (numericCycleProfileWeight profile) _ _
    (fun index _ => actual_raw_strong_log_divisor_row loops profile positive (index + 1) (Nat.zero_lt_succ index))
  rw [rows, int_prefix_sum_neg]
  apply congrArg Int.neg
  have lifted : IntPrefixSum (numericCycleProfileWeight profile) (fun first =>
      IntPrefixSum (numericCycleProfileWeight profile / (first + 1)) (fun second => mobiusSource (first + 1) *
        strongProfilePeriodTerm loops profile ((first + 1) * (second + 1))
          (Nat.mul_pos (Nat.zero_lt_succ first) (Nat.zero_lt_succ second)))) =
      IntPrefixSum (numericCycleProfileWeight profile) (fun first =>
        IntPrefixSum (numericCycleProfileWeight profile / (first + 1)) (fun second => mobiusSource (first + 1) *
          strongProfilePeriodValue loops profile ((first + 1) * (second + 1)))) := by
    apply int_prefix_sum_congr
    intro first _
    apply int_prefix_sum_congr
    intro second _
    unfold strongProfilePeriodValue
    rw [dite_eq_left (Nat.mul_pos (Nat.zero_lt_succ first) (Nat.zero_lt_succ second))]
  exact lifted.trans ((actual_mobius_whole_product_sum_cancellation (numericCycleProfileWeight profile) positive
    (strongProfilePeriodValue loops profile)).trans (strong_actual_period_value_unit loops profile))

end ReducibleFlow.Formal

