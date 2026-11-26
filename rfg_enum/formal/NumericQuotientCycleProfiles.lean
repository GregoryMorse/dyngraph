module
public import NumericNormalizedOrbitContent

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

def numericCycleProfileQuotient (profile : NumericCycleProfile) (period : Nat)
    (periodPositive : 0 < period) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := fun length => profile.multiplicity (period * length)
  zero := by simp only [Nat.mul_zero, profile.zero]
  outside length above := by
    have lower := Nat.mul_le_mul_right length (Nat.succ_le_of_lt periodPositive)
    simp only [Nat.one_mul] at lower
    exact profile.outside (period * length) (Nat.lt_of_lt_of_le above lower)

theorem numeric_normalized_return_multiplicity (cycles : FiniteListing I) (witness : I)
    (sizes : I → Nat) (positive : ∀ index, 0 < sizes index) (length : Nat)
    (divides : ∀ index, length + 1 ∣ sizes index) (returnLength : Nat) :
    (numericNormalizedReturnProfile cycles witness sizes length).multiplicity returnLength =
      CycleIndexLengthInventory cycles sizes ((length + 1) * returnLength) := by
  let offsets := normalizedCycleOffsets cycles witness sizes length
  let enumeration := nonemptyCycleEnumeration cycles witness
  have values : ∀ index,
      (if sizes index = (length + 1) * returnLength then (1 : Nat) else 0) =
        (if offsets (enumeration.forward index) + 1 = returnLength then 1 else 0) := by
    intro index
    have product := normalized_cycle_offsets_length cycles witness sizes positive length divides index
    have matching : offsets (enumeration.forward index) + 1 = returnLength ↔
        sizes index = (length + 1) * returnLength := by
      constructor
      · intro same
        exact product.symm.trans (congrArg (fun value => (length + 1) * value) same)
      · intro same
        exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ length) (product.trans same)
    by_cases fits : sizes index = (length + 1) * returnLength
    · rw [if_pos fits, if_pos (matching.mpr fits)]
    · rw [if_neg fits, if_neg (fun same => fits (matching.mp same))]
  have counted := weighted_sum_relabel cycles (finListing (cycles.elements.length - 1 + 1)) enumeration
    (fun index => if sizes index = (length + 1) * returnLength then (1 : Nat) else 0)
    (fun index => if offsets index + 1 = returnLength then 1 else 0) values
  have inventory := permutation_orbit_inventory_atlas (returnCycleVertexListing offsets)
    (finListing (cycles.elements.length - 1 + 1)) (returnCyclePermutation offsets)
    (fun index => offsets index + 1) (fun index => Nat.zero_lt_succ (offsets index)) (returnCycleAtlas offsets)
  exact (congrFun inventory returnLength).trans counted.symm

theorem numeric_normalized_return_quotient_profile (cycles : FiniteListing I) (witness : I)
    (sizes : I → Nat) (positive : ∀ index, 0 < sizes index) (length : Nat)
    (divides : ∀ index, length + 1 ∣ sizes index) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity) :
    (numericNormalizedReturnProfile cycles witness sizes length).multiplicity =
      (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)).multiplicity :=
  funext (fun returnLength => (numeric_normalized_return_multiplicity cycles witness sizes positive length divides returnLength).trans
    (congrFun same ((length + 1) * returnLength)))

theorem numeric_normalized_single_orbit_quotient_formula (cycles : FiniteListing I) (witness : I)
    (sizes : I → Nat) (positive : ∀ index, 0 < sizes index) (length : Nat)
    (divides : ∀ index, length + 1 ∣ sizes index) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity) :
    numericNormalizedSingleOrbitContent cycles witness sizes length =
      (length + 1) ^ (cycles.elements.length - 1) *
        (profile.multiplicity (length + 1) *
          numericFixedHeaderTable (numericCycleProfileRemoveUnit
            (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)))) := by
  have quotient := numeric_normalized_return_quotient_profile cycles witness sizes positive length divides profile same
  have header := numeric_fixed_header_table_profile_invariant
    (numericCycleProfileRemoveUnit (numericNormalizedReturnProfile cycles witness sizes length))
    (numericCycleProfileRemoveUnit (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)))
    (congrArg (fun inventory => removeOrbitInventory inventory 1) quotient)
  rw [numeric_normalized_single_orbit_gamma cycles witness sizes positive length divides, congrFun same (length + 1), header]

theorem numeric_quotient_unit_removal_decreases (vertices : FiniteListing V) (cycles : FiniteListing I)
    (witness : I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (length : Nat)
    (divides : ∀ index, length + 1 ∣ sizes index) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity)
    (present : 0 < profile.multiplicity (length + 1)) :
    numericCycleProfileWeight (numericCycleProfileRemoveUnit
        (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length))) <
      numericCycleProfileWeight profile := by
  have quotient := numeric_normalized_return_quotient_profile cycles witness sizes positive length divides profile same
  have remainderWeight := numeric_cycle_profile_weight_invariant
    (numericCycleProfileRemoveUnit (numericNormalizedReturnProfile cycles witness sizes length))
    (numericCycleProfileRemoveUnit (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)))
    (congrArg (fun inventory => removeOrbitInventory inventory 1) quotient)
  have inputSame := (permutation_orbit_inventory_atlas vertices cycles permutation sizes positive atlas).trans same
  have inputWeight := (numeric_cycle_profile_weight_invariant (actualPermutationNumericProfile vertices permutation)
    profile inputSame).symm.trans (actual_permutation_numeric_profile_weight vertices permutation)
  have normalizedPresent : 0 < (numericNormalizedReturnProfile cycles witness sizes length).multiplicity 1 := by
    rw [congrFun quotient 1]
    simpa only [numericCycleProfileQuotient, Nat.mul_one] using present
  rw [← remainderWeight, inputWeight]
  exact numeric_normalized_return_unit_removal_decreases vertices cycles witness permutation sizes positive atlas length divides normalizedPresent

theorem numeric_cycle_profile_atlas_cycle_count (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity) :
    numericCycleProfileCycleCount profile = cycles.elements.length := by
  let actual := actualPermutationNumericProfile vertices permutation
  have actualCount : numericCycleProfileCycleCount actual = (permutationOrbitListing vertices permutation).elements.length := by
    unfold numericCycleProfileCycleCount
    rw [actual_permutation_numeric_profile_weight, actual_permutation_numeric_profile_inventory]
    exact (permutation_orbit_inventory_total vertices permutation vertices.elements.length
      (finite_permutation_orbit_length_bounded vertices permutation)).symm
  have inputSame := (permutation_orbit_inventory_atlas vertices cycles permutation sizes positive atlas).trans same
  exact (numeric_cycle_profile_cycle_count_invariant actual profile inputSame).symm.trans
    (actualCount.trans (permutation_orbit_listing_length_atlas vertices cycles permutation sizes positive atlas))

theorem numeric_single_orbit_profile_content_formula (vertices : FiniteListing V) (cycles : FiniteListing I)
    (witness : I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (length : Nat)
    (divides : ∀ index, length + 1 ∣ sizes index) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity) (anchor : V) :
    ExactSingleOrbitDecoratedNumber vertices permutation length anchor =
      (length + 1) ^ (numericCycleProfileCycleCount profile - 1) *
        (profile.multiplicity (length + 1) *
          numericFixedHeaderTable (numericCycleProfileRemoveUnit
            (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)))) := by
  have content := (numeric_normalized_single_orbit_content_formula vertices cycles witness permutation sizes positive atlas
    length divides anchor).trans
      (numeric_normalized_single_orbit_quotient_formula cycles witness sizes positive length divides profile same)
  rw [numeric_cycle_profile_atlas_cycle_count vertices cycles permutation sizes positive atlas profile same]
  exact content

end ReducibleFlow.Formal

