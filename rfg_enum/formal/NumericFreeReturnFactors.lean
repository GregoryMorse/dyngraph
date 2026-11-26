module
public import NumericFixedHeaderSelectionRecurrences

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

variable {V : Type}

def numericCycleProfileCycleCount (profile : NumericCycleProfile) : Nat :=
  NatPrefixSum (numericCycleProfileWeight profile + 1) profile.multiplicity

theorem actual_numeric_cycle_profile_cycle_count (vertices : FiniteListing V) (permutation : LabelIso V V) :
    numericCycleProfileCycleCount (actualPermutationNumericProfile vertices permutation) =
      (permutationOrbitListing vertices permutation).elements.length := by
  unfold numericCycleProfileCycleCount
  rw [actual_permutation_numeric_profile_weight, actual_permutation_numeric_profile_inventory]
  exact (permutation_orbit_inventory_total vertices permutation vertices.elements.length
    (finite_permutation_orbit_length_bounded vertices permutation)).symm

theorem actual_numeric_unmarked_return_choices (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) :
    EquivariantUnmarkedReturnChoices vertices permutation selected =
      2 ^ numericCycleProfileCycleCount (actualUnmarkedNumericProfile vertices permutation selected) := by
  let cycles := permutationOrbitListing vertices permutation
  let sizes := finiteOrbitPeriod vertices permutation
  let positive := finite_orbit_period_positive vertices permutation
  let atlas := finitePermutationCycleAtlas vertices permutation
  let chosen := (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward selected
  let remainder := complementInvariantPredicate permutation selected
  have remainderCount := permutation_orbit_listing_length_atlas
    (subtypeListing vertices (fun vertex => ¬ selected.val vertex))
    (selectedCycleListing cycles permutation sizes positive atlas remainder)
    (invariantSubsetPermutation permutation remainder)
    (fun index : SelectedCycleIndex permutation sizes positive atlas remainder => sizes index.val)
    (fun index => positive index.val) (selectedCycleAtlas permutation sizes positive atlas remainder)
  have remainderSize : (selectedCycleListing cycles permutation sizes positive atlas remainder).elements.length =
      selectionSize cycles.elements (fun index => ¬ chosen index) :=
    selection_size_listing cycles (fun index => ¬ chosen index)
  have complementary := selection_size_complement cycles.elements chosen
  have numericCount := actual_numeric_cycle_profile_cycle_count
    (subtypeListing vertices (fun vertex => ¬ selected.val vertex)) (invariantSubsetPermutation permutation remainder)
  have count : numericCycleProfileCycleCount (actualUnmarkedNumericProfile vertices permutation selected) =
      cycles.elements.length - selectionSize cycles.elements chosen := by
    have size := numericCount.trans (remainderCount.trans remainderSize)
    change numericCycleProfileCycleCount (actualUnmarkedNumericProfile vertices permutation selected) =
      selectionSize cycles.elements (fun index => ¬ chosen index) at size
    omega
  exact (equivariant_unmarked_return_choices_atlas vertices cycles permutation sizes positive atlas selected).trans
    (congrArg (fun exponent => 2 ^ exponent) count.symm)

theorem actual_numeric_fixed_header_return_factor_recurrence (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (numericFixedHeaderTable (actualPermutationNumericProfile vertices permutation) : Int) =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        numericMarkedReturnCoreTable (actualUnmarkedNumericProfile vertices permutation selected)
          (actualMarkedNumericProfile vertices permutation selected) *
            (2 ^ numericCycleProfileCycleCount (actualUnmarkedNumericProfile vertices permutation selected) : Nat))).sum :=
  (actual_numeric_fixed_header_selection_recurrence vertices permutation).trans
    (congrArg List.sum (List.map_congr_left
      (l := (invariantPredicateListing vertices permutation).elements) (fun selected _ =>
        congrArg (fun factor : Nat => numericMarkedReturnCoreTable
          (actualUnmarkedNumericProfile vertices permutation selected) (actualMarkedNumericProfile vertices permutation selected) *
            (factor : Int)) (actual_numeric_unmarked_return_choices vertices permutation selected))))

theorem numeric_fixed_header_return_factor_recurrence (profile : NumericCycleProfile) :
    (numericFixedHeaderTable profile : Int) =
      ((invariantPredicateListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).elements.map
        (fun selected => numericMarkedReturnCoreTable
          (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected)
          (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected) *
            (2 ^ numericCycleProfileCycleCount
              (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile)
                (numericCycleProfilePermutation profile) selected) : Nat))).sum :=
  (numeric_fixed_header_selection_recurrence profile).trans
    (congrArg List.sum (List.map_congr_left
      (l := (invariantPredicateListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).elements)
      (fun selected _ => congrArg (fun factor : Nat => numericMarkedReturnCoreTable
        (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected)
        (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected) *
          (factor : Int))
        (actual_numeric_unmarked_return_choices (numericCycleProfileVertexListing profile)
          (numericCycleProfilePermutation profile) selected))))

end ReducibleFlow.Formal

