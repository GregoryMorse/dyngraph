module
public import NumericPointedRegionCounts
public import NormalizedContentTermination

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

noncomputable def numericNormalizedReturnProfile (cycles : FiniteListing I) (witness : I)
    (sizes : I → Nat) (length : Nat) : NumericCycleProfile :=
  actualPermutationNumericProfile (returnCycleVertexListing (normalizedCycleOffsets cycles witness sizes length))
    (returnCyclePermutation (normalizedCycleOffsets cycles witness sizes length))

noncomputable def numericNormalizedSingleOrbitContent (cycles : FiniteListing I) (witness : I)
    (sizes : I → Nat) (length : Nat) : Nat :=
  (length + 1) ^ (cycles.elements.length - 1) *
    numericPointedRegionTable (numericNormalizedReturnProfile cycles witness sizes length)

theorem numeric_normalized_single_orbit_content_formula (vertices : FiniteListing V) (cycles : FiniteListing I)
    (witness : I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (length : Nat)
    (divides : ∀ index, length + 1 ∣ sizes index) (anchor : V) :
    ExactSingleOrbitDecoratedNumber vertices permutation length anchor =
      numericNormalizedSingleOrbitContent cycles witness sizes length :=
  (exact_single_orbit_number_general_cycle_formula vertices cycles witness permutation sizes positive atlas length divides anchor).trans
    (congrArg (fun number => (length + 1) ^ (cycles.elements.length - 1) * number)
      (numeric_pointed_region_table_model
        (returnCycleVertexListing (normalizedCycleOffsets cycles witness sizes length))
        (returnCyclePermutation (normalizedCycleOffsets cycles witness sizes length))
        (numericNormalizedReturnProfile cycles witness sizes length) rfl))

theorem numeric_normalized_return_profile_original_weight (vertices : FiniteListing V) (cycles : FiniteListing I)
    (witness : I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (length : Nat)
    (divides : ∀ index, length + 1 ∣ sizes index) :
    vertices.elements.length = (length + 1) *
      numericCycleProfileWeight (numericNormalizedReturnProfile cycles witness sizes length) := by
  have original := normalized_cycle_atlas_original_size vertices permutation length
    (normalizedCycleOffsets cycles witness sizes length)
    (normalizedCycleAtlas cycles witness permutation sizes positive atlas length divides)
  exact original.trans (congrArg (fun count => (length + 1) * count)
    (actual_permutation_numeric_profile_weight
      (returnCycleVertexListing (normalizedCycleOffsets cycles witness sizes length))
      (returnCyclePermutation (normalizedCycleOffsets cycles witness sizes length))).symm)

theorem numeric_normalized_return_unit_removal_decreases (vertices : FiniteListing V) (cycles : FiniteListing I)
    (witness : I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (length : Nat)
    (divides : ∀ index, length + 1 ∣ sizes index)
    (present : 0 < (numericNormalizedReturnProfile cycles witness sizes length).multiplicity 1) :
    numericCycleProfileWeight (numericCycleProfileRemoveUnit
        (numericNormalizedReturnProfile cycles witness sizes length)) < vertices.elements.length := by
  let profile := numericNormalizedReturnProfile cycles witness sizes length
  have smaller := numeric_unit_cycle_removal_strict profile present
  have returnPositive : 0 < numericCycleProfileWeight profile :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) smaller
  rw [numeric_unit_cycle_removal_weight profile present,
    numeric_normalized_return_profile_original_weight vertices cycles witness permutation sizes positive atlas length divides]
  exact normalized_cycle_header_remainder_decreases (length + 1) (numericCycleProfileWeight profile)
    (Nat.zero_lt_succ length) returnPositive

theorem selected_single_orbit_content_numeric (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V)
    (selected : AnchoredInvariantSelection permutation anchor) (length : Nat)
    (divides : ∀ index : SelectedCycleIndex permutation sizes positive atlas selected.val, length + 1 ∣ sizes index.val) :
    ExactSingleOrbitDecoratedNumber (subtypeListing vertices selected.val.val)
        (invariantSubsetPermutation permutation selected.val) length ⟨anchor, selected.property⟩ =
      numericNormalizedSingleOrbitContent (selectedCycleListing cycles permutation sizes positive atlas selected.val)
        (selectedAnchorCycle permutation sizes positive atlas anchor selected)
        (fun index : SelectedCycleIndex permutation sizes positive atlas selected.val => sizes index.val) length :=
  numeric_normalized_single_orbit_content_formula (subtypeListing vertices selected.val.val)
    (selectedCycleListing cycles permutation sizes positive atlas selected.val)
    (selectedAnchorCycle permutation sizes positive atlas anchor selected)
    (invariantSubsetPermutation permutation selected.val)
    (fun index : SelectedCycleIndex permutation sizes positive atlas selected.val => sizes index.val)
    (fun index => positive index.val) (selectedCycleAtlas permutation sizes positive atlas selected.val)
    length divides ⟨anchor, selected.property⟩

theorem positive_period_product_unit_iff (period total returnLength : Nat)
    (positive : 0 < period) (product : period * returnLength = total) :
    returnLength = 1 ↔ total = period := by
  constructor
  · intro unit
    rw [unit, Nat.mul_one] at product
    exact product.symm
  · intro totalUnit
    have same := product.trans totalUnit
    by_cases zero : returnLength = 0
    · rw [zero, Nat.mul_zero] at same
      omega
    · by_cases unit : returnLength = 1
      · exact unit
      · have lower := Nat.mul_le_mul_left period (show 2 ≤ returnLength by omega)
        rw [same] at lower
        omega

theorem numeric_normalized_return_unit_inventory (cycles : FiniteListing I) (witness : I)
    (sizes : I → Nat) (positive : ∀ index, 0 < sizes index) (length : Nat)
    (divides : ∀ index, length + 1 ∣ sizes index) :
    (numericNormalizedReturnProfile cycles witness sizes length).multiplicity 1 =
      CycleIndexLengthInventory cycles sizes (length + 1) := by
  let offsets := normalizedCycleOffsets cycles witness sizes length
  let enumeration := nonemptyCycleEnumeration cycles witness
  have values : ∀ index, (if sizes index = length + 1 then (1 : Nat) else 0) =
      (if offsets (enumeration.forward index) + 1 = 1 then 1 else 0) := by
    intro index
    have product := normalized_cycle_offsets_length cycles witness sizes positive length divides index
    have unit := positive_period_product_unit_iff (length + 1) (sizes index)
      (offsets (enumeration.forward index) + 1) (Nat.zero_lt_succ length) product
    by_cases fits : sizes index = length + 1
    · rw [if_pos fits, if_pos (unit.mpr fits)]
    · rw [if_neg fits, if_neg (fun returned => fits (unit.mp returned))]
  have counted := weighted_sum_relabel cycles (finListing (cycles.elements.length - 1 + 1)) enumeration
    (fun index => if sizes index = length + 1 then (1 : Nat) else 0)
    (fun index => if offsets index + 1 = 1 then 1 else 0) values
  have inventory := permutation_orbit_inventory_atlas (returnCycleVertexListing offsets)
    (finListing (cycles.elements.length - 1 + 1)) (returnCyclePermutation offsets)
    (fun index => offsets index + 1) (fun index => Nat.zero_lt_succ (offsets index)) (returnCycleAtlas offsets)
  exact (congrFun inventory 1).trans counted.symm

theorem numeric_normalized_single_orbit_gamma (cycles : FiniteListing I) (witness : I)
    (sizes : I → Nat) (positive : ∀ index, 0 < sizes index) (length : Nat)
    (divides : ∀ index, length + 1 ∣ sizes index) :
    numericNormalizedSingleOrbitContent cycles witness sizes length =
      (length + 1) ^ (cycles.elements.length - 1) *
        (CycleIndexLengthInventory cycles sizes (length + 1) *
          numericFixedHeaderTable (numericCycleProfileRemoveUnit (numericNormalizedReturnProfile cycles witness sizes length))) := by
  unfold numericNormalizedSingleOrbitContent numericPointedRegionTable
  rw [numeric_normalized_return_unit_inventory cycles witness sizes positive length divides]

end ReducibleFlow.Formal

