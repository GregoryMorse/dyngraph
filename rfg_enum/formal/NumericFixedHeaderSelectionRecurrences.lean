module
public import NumericMarkedSinkInventoryConvolution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

variable {V I C : Type}

theorem actual_numeric_fixed_header_selection_recurrence (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (numericFixedHeaderTable (actualPermutationNumericProfile vertices permutation) : Int) =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        numericMarkedReturnCoreTable (actualUnmarkedNumericProfile vertices permutation selected)
          (actualMarkedNumericProfile vertices permutation selected) *
            (EquivariantUnmarkedReturnChoices vertices permutation selected : Int))).sum := by
  have values := congrArg List.sum (List.map_congr_left
    (l := (invariantPredicateListing vertices permutation).elements) (fun selected _ =>
      congrArg (fun count : Int => count * (EquivariantUnmarkedReturnChoices vertices permutation selected : Int))
        (actual_numeric_marked_return_core_table_model vertices permutation selected)))
  exact (congrArg (fun count : Nat => (count : Int))
    (numeric_fixed_header_table_model vertices permutation (actualPermutationNumericProfile vertices permutation) rfl)).symm.trans
      ((actual_fixed_header_marked_inventory_source_formula vertices permutation).trans
        ((equivariant_marked_support_inventory_expression vertices permutation).symm.trans values))

theorem numeric_fixed_header_selection_recurrence (profile : NumericCycleProfile) :
    (numericFixedHeaderTable profile : Int) =
      ((invariantPredicateListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).elements.map
        (fun selected => numericMarkedReturnCoreTable
          (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected)
          (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected) *
          (EquivariantUnmarkedReturnChoices (numericCycleProfileVertexListing profile)
            (numericCycleProfilePermutation profile) selected : Int))).sum := by
  have normalized := actual_numeric_fixed_header_selection_recurrence (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile)
  have same := numeric_fixed_header_table_profile_invariant
    (actualPermutationNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)) profile
    (numeric_cycle_profile_permutation_inventory profile)
  exact (congrArg (fun count : Nat => (count : Int)) same).symm.trans normalized

noncomputable def numericFixedHeaderMarkedCoreProfileValue (vertices : FiniteListing V)
    (cycles : FiniteListing I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C) : FiberSelectionVector cycles tag → Int :=
  fiberConstantIntegerValue (fiberSelectionVector cycles tag) (fun selected =>
    let marks := (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected
    numericMarkedReturnCoreTable (actualUnmarkedNumericProfile vertices permutation marks)
      (actualMarkedNumericProfile vertices permutation marks))

theorem fixed_header_marked_core_profile_numeric (vertices : FiniteListing V)
    (cycles : FiniteListing I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C) :
    fixedHeaderMarkedCoreProfileValue vertices cycles permutation sizes positive atlas tag =
      numericFixedHeaderMarkedCoreProfileValue vertices cycles permutation sizes positive atlas tag := by
  unfold fixedHeaderMarkedCoreProfileValue numericFixedHeaderMarkedCoreProfileValue
  apply congrArg (fiberConstantIntegerValue (fiberSelectionVector cycles tag))
  funext selected
  exact actual_numeric_marked_return_core_table_model vertices permutation
    ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected)

theorem numeric_fixed_header_marked_core_profile_value_at (vertices : FiniteListing V)
    (cycles : FiniteListing I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (selected : I → Prop) :
    numericFixedHeaderMarkedCoreProfileValue vertices cycles permutation sizes positive atlas tag
        (fiberSelectionVector cycles tag selected) =
      numericMarkedReturnCoreTable
        (actualUnmarkedNumericProfile vertices permutation
          ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected))
        (actualMarkedNumericProfile vertices permutation
          ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected)) := by
  rw [← fixed_header_marked_core_profile_numeric]
  exact (fixed_header_marked_core_profile_value_at vertices cycles permutation sizes positive atlas tag respects selected).trans
    (actual_numeric_marked_return_core_table_model vertices permutation
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected))

theorem actual_numeric_fixed_header_cycle_profile_recurrence (vertices : FiniteListing V)
    (cycles : FiniteListing I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) :
    (numericFixedHeaderTable (actualPermutationNumericProfile vertices permutation) : Int) =
      ((fiberSelectionVectorListing cycles (cycleLengthClassListing cycles sizes) (cycleLengthTag sizes)).elements.map
        (fun counts => ((cycleLengthClassListing cycles sizes).elements.map (fun c =>
          (Binomial (PermutationOrbitInventory vertices permutation (cycleClassLength sizes c)) (counts c).val : Int))).prod *
            (2 ^ ((cycleLengthClassListing cycles sizes).elements.map (fun c =>
              PermutationOrbitInventory vertices permutation (cycleClassLength sizes c) - (counts c).val)).sum : Nat) *
              numericFixedHeaderMarkedCoreProfileValue vertices cycles permutation sizes positive atlas (cycleLengthTag sizes) counts)).sum := by
  have recurrence := actual_fixed_header_cycle_profile_formula vertices cycles permutation sizes positive atlas
  rw [fixed_header_marked_core_profile_numeric] at recurrence
  exact (congrArg (fun count : Nat => (count : Int))
    (numeric_fixed_header_table_model vertices permutation (actualPermutationNumericProfile vertices permutation) rfl)).symm.trans recurrence

end ReducibleFlow.Formal

