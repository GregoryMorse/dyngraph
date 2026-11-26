module
public import StrongLogProfileDivisorGetters
public import ProductDivisorIntegerSums

@[expose] public section

/-! The ACTUAL complete primitive graph CLASS coefficient is the full
period sum of the actual Strong graph classes with exact source factors. -/
namespace ReducibleFlow.Formal

noncomputable def actualStrongClassCoefficient (loops : Bool) (profile : NumericCycleProfile) : Int :=
  (arithmeticCycleClassWeight profile * actualStrongProfileCount loops profile : Nat)

noncomputable def strongProfilePeriodTerm (loops : Bool) (profile : NumericCycleProfile) (d : Nat)
    (positive : 0 < d) : Int := by
  classical
  exact if NumericCycleProfileDivisible profile d then
    (nativeFactorialDilationFactor (numericCycleProfileWeight profile) d : Int) *
      actualStrongClassCoefficient loops (numericCycleProfileQuotient profile d positive) else 0

theorem strong_positive_profile_cycle_count (profile : NumericCycleProfile)
    (positive : 0 < numericCycleProfileWeight profile) : numericCycleProfileCycleCount profile ≠ 0 := by
  intro empty
  let vertices := numericCycleProfileVertexListing profile
  let cycles := numericCycleProfileIndexListing profile
  have count := numeric_cycle_profile_atlas_cycle_count vertices cycles (numericCycleProfilePermutation profile)
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
    (numericCycleProfileAtlas profile) profile (numeric_cycle_profile_index_inventory profile)
  have none := List.length_eq_zero_iff.mp (count.symm.trans empty)
  have wordEmpty : unrestrictedCycleProfileWord profile = [] := by
    rw [unrestricted_profile_word_listing]
    change (cycles.elements.map (numericCycleProfileIndexLength profile)) = []
    rw [none]
    rfl
  have weight := unrestricted_profile_word_weight profile
  rw [wordEmpty, List.sum_nil] at weight
  omega

theorem actual_strong_class_coefficient_inventory_invariant (loops : Bool) (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) :
    actualStrongClassCoefficient loops first = actualStrongClassCoefficient loops second := by
  unfold actualStrongClassCoefficient
  rw [log_ci_class_weight_inventory_invariant first second same, actual_strong_profile_count_invariant loops first second same]

theorem raw_strong_actual_complete_period_coefficient (loops : Bool) (profile : NumericCycleProfile)
    (positive : 0 < numericCycleProfileWeight profile) :
    rawStrongSingleOrbitProfileCell loops profile =
      -IntPrefixSum (numericCycleProfileWeight profile) (fun index => strongProfilePeriodTerm loops profile (index + 1) (Nat.zero_lt_succ index)) := by
  classical
  have nonempty := strong_positive_profile_cycle_count profile positive
  unfold rawStrongSingleOrbitProfileCell rawStrongSingleOrbitProfileFixed
  rw [Int.neg_mul]
  apply congrArg Int.neg
  unfold NatPrefixSum IntPrefixSum
  rw [← sum_map_nat_cast, ← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro index _
  dsimp only
  unfold strongProfilePeriodTerm actualStrongClassCoefficient
  by_cases divisible : NumericCycleProfileDivisible profile (index.val + 1)
  · rw [ite_eq_left divisible]
    have exactCell := congrArg (fun value : Nat => (value : Int))
      (strong_single_orbit_class_count_dilation loops profile index.val nonempty divisible)
    simpa only [Int.natCast_mul] using exactCell
  · rw [ite_eq_right divisible]
    unfold numericStrongSingleOrbitContent
    rw [ite_eq_right nonempty, ite_eq_right divisible, Int.natCast_zero, Int.mul_zero]

end ReducibleFlow.Formal

