module
public import NumericOrdinaryVectorRecurrences

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem numeric_fixed_header_core_value_at_selection (profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) :
    numericFixedHeaderMarkedCoreProfileValue (numericCycleProfileVertexListing profile)
      (numericCycleProfileIndexListing profile) (numericCycleProfilePermutation profile)
      (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
      (numericCycleProfileAtlas profile) (fun index => index.fst)
      ((numericCycleSelectionVectorLabels profile).forward selected) =
        numericMarkedReturnCoreTable (numericCycleRemainderProfile profile selected)
          (numericCycleSelectedProfile profile selected) := by
  rw [← numeric_cycle_prefix_selection_vector profile selected]
  have observed := numeric_fixed_header_marked_core_profile_value_at (numericCycleProfileVertexListing profile)
    (numericCycleProfileIndexListing profile) (numericCycleProfilePermutation profile)
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
    (numericCycleProfileAtlas profile) (fun index => index.fst)
    (fun _ _ same => congrArg Fin.val same) (numericCycleSelectionPredicate profile selected)
  have normalized := numeric_marked_return_core_table_profile_invariant
    (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
      (numericCycleSelectionMarks profile selected)) (numericCycleRemainderProfile profile selected)
    (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
      (numericCycleSelectionMarks profile selected)) (numericCycleSelectedProfile profile selected)
    (numeric_cycle_selection_actual_unmarked_profile profile selected)
    (numeric_cycle_selection_actual_marked_profile profile selected)
  exact observed.trans normalized

theorem numeric_fixed_header_return_factor_at_selection (profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) :
    2 ^ ((numericCycleProfileIndexListing profile).elements.length -
      ((finListing (profile.bound + 1)).elements.map (fun length =>
        (((numericCycleSelectionVectorLabels profile).forward selected) length).val)).sum) =
      2 ^ numericCycleProfileCycleCount (numericCycleRemainderProfile profile selected) := by
  rw [← numeric_cycle_prefix_selection_vector profile selected,
    fiber_selection_vector_total]
  have observed := equivariant_unmarked_return_choices_atlas (numericCycleProfileVertexListing profile)
    (numericCycleProfileIndexListing profile) (numericCycleProfilePermutation profile)
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
    (numericCycleProfileAtlas profile) (numericCycleSelectionMarks profile selected)
  dsimp only [numericCycleSelectionMarks] at observed
  rw [(cycleAtlasInvariantSelectionLabels (numericCycleProfilePermutation profile)
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
    (numericCycleProfileAtlas profile)).right_inverse] at observed
  have normalized := actual_numeric_unmarked_return_choices (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) (numericCycleSelectionMarks profile selected)
  have counts := numeric_cycle_profile_cycle_count_invariant
    (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
      (numericCycleSelectionMarks profile selected)) (numericCycleRemainderProfile profile selected)
    (numeric_cycle_selection_actual_unmarked_profile profile selected)
  exact observed.symm.trans (normalized.trans (congrArg (fun count => 2 ^ count) counts))

theorem numeric_fixed_header_multiplicity_vector_recurrence (profile : NumericCycleProfile) :
    (numericFixedHeaderTable profile : Int) =
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        numericCycleSelectionBinomial profile selected *
          ((2 ^ numericCycleProfileCycleCount (numericCycleRemainderProfile profile selected) : Nat) *
            numericMarkedReturnCoreTable (numericCycleRemainderProfile profile selected)
              (numericCycleSelectedProfile profile selected)))).sum := by
  let value := fun counts : FiberSelectionVector (numericCycleProfileIndexListing profile) (fun index => index.fst) =>
    (2 ^ ((numericCycleProfileIndexListing profile).elements.length -
      ((finListing (profile.bound + 1)).elements.map (fun length => (counts length).val)).sum) : Nat) *
        numericFixedHeaderMarkedCoreProfileValue (numericCycleProfileVertexListing profile)
          (numericCycleProfileIndexListing profile) (numericCycleProfilePermutation profile)
          (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
          (numericCycleProfileAtlas profile) (fun index => index.fst) counts
  have recurrence := actual_fixed_header_cycle_histogram_formula (numericCycleProfileVertexListing profile)
    (numericCycleProfileIndexListing profile) (finListing (profile.bound + 1))
    (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
    (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile)
    (fun index => index.fst) (fun _ _ same => congrArg Fin.val same)
  rw [fixed_header_marked_core_profile_numeric] at recurrence
  have grouped := numeric_cycle_vector_histogram_sum profile value
    (fun selected => (2 ^ numericCycleProfileCycleCount (numericCycleRemainderProfile profile selected) : Nat) *
      numericMarkedReturnCoreTable (numericCycleRemainderProfile profile selected) (numericCycleSelectedProfile profile selected))
    (by
      intro selected
      dsimp only [value]
      rw [numeric_fixed_header_return_factor_at_selection, numeric_fixed_header_core_value_at_selection])
  apply recurrence.trans
  apply Eq.trans _ grouped
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  dsimp only [value]
  exact Int.mul_assoc _ _ _

end ReducibleFlow.Formal

