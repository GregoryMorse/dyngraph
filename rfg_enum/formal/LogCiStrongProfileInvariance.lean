module
public import LogCiProfileSourceCoefficients
public import PrimitiveLogStrongSetCounts

@[expose] public section

/-! Complete actual Strong/primitive graph coefficient invariance under
profile-bound rebasing. Full cycle multiplicities and class weights kept. -/
namespace ReducibleFlow.Formal

theorem log_ci_class_weight_inventory_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) : arithmeticCycleClassWeight first = arithmeticCycleClassWeight second := by
  let vertices := numericCycleProfileVertexListing first
  let permutation := numericCycleProfilePermutation first
  have original := permutation_inventory_weight_arithmetic_model vertices permutation first
    (numeric_cycle_profile_permutation_inventory first)
  have rebased := permutation_inventory_weight_arithmetic_model vertices permutation second
    ((numeric_cycle_profile_permutation_inventory first).trans same)
  rw [same] at original
  exact original.symm.trans rebased

theorem log_ci_strong_orbit_content_inventory_invariant (loops : Bool) (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) (length : Nat) :
    numericStrongSingleOrbitContent loops first length = numericStrongSingleOrbitContent loops second length := by
  classical
  have cycleCount := numeric_cycle_profile_cycle_count_invariant first second same
  have divides : NumericCycleProfileDivisible first (length + 1) ↔ NumericCycleProfileDivisible second (length + 1) := by
    rw [log_ci_profile_divisible_all_lengths, log_ci_profile_divisible_all_lengths, same]
  have quotient : (numericCycleProfileQuotient first (length + 1) (Nat.zero_lt_succ length)).multiplicity =
      (numericCycleProfileQuotient second (length + 1) (Nat.zero_lt_succ length)).multiplicity := by
    funext index
    exact congrFun same ((length + 1) * index)
  unfold numericStrongSingleOrbitContent
  rw [cycleCount]
  by_cases empty : numericCycleProfileCycleCount second = 0
  · rw [ite_eq_left empty, ite_eq_left empty]
  · rw [ite_eq_right empty, ite_eq_right empty]
    by_cases firstDivides : NumericCycleProfileDivisible first (length + 1)
    · rw [ite_eq_left firstDivides, ite_eq_left (divides.mp firstDivides),
        actual_strong_profile_count_invariant loops _ _ quotient]
    · rw [ite_eq_right firstDivides, ite_eq_right (fun present => firstDivides (divides.mpr present))]

theorem log_ci_raw_strong_profile_inventory_invariant (loops : Bool) (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) : rawStrongSingleOrbitProfileCell loops first = rawStrongSingleOrbitProfileCell loops second := by
  have weights := numeric_cycle_profile_weight_invariant first second same
  have functions : numericStrongSingleOrbitContent loops first = numericStrongSingleOrbitContent loops second :=
    funext (log_ci_strong_orbit_content_inventory_invariant loops first second same)
  unfold rawStrongSingleOrbitProfileCell rawStrongSingleOrbitProfileFixed
  rw [log_ci_class_weight_inventory_invariant first second same, weights, functions]

noncomputable def logCiRawProfileDivisorTerm (loops : Bool) (profile : NumericCycleProfile) (d : Nat)
    (positive : 0 < d) (factor : Int) : Int := by
  classical
  exact if NumericCycleProfileDivisible profile d then factor * rawStrongSingleOrbitProfileCell loops
    (numericCycleProfileQuotient profile d positive) else 0

theorem log_ci_actual_profile_divisor_value (loops : Bool) (n d : Nat) (output : CyclePartition n)
    (positive : 0 < d) (factor : Int) :
    logCiProfileDivisorValue (rawStrongSingleOrbitProfileSeries loops) n d output positive factor =
      logCiRawProfileDivisorTerm loops (cyclePartitionNumericProfile n output) d positive factor := by
  classical
  unfold logCiProfileDivisorValue logCiRawProfileDivisorTerm
  by_cases divides : NumericCycleProfileDivisible (cyclePartitionNumericProfile n output) d
  · rw [dite_eq_left divides, ite_eq_left divides]
    change factor * rawStrongSingleOrbitProfileCell loops
      (cyclePartitionNumericProfile (n / d) (logCiQuotientPartition n d output positive divides)) = _
    rw [log_ci_raw_strong_profile_inventory_invariant loops
      (cyclePartitionNumericProfile (n / d) (logCiQuotientPartition n d output positive divides))
      (numericCycleProfileQuotient (cyclePartitionNumericProfile n output) d positive) rfl]
  · rw [dite_eq_right divides, ite_eq_right divides]

end ReducibleFlow.Formal

