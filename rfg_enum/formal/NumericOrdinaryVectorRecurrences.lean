module
public import NumericCycleVectorGrouping
public import EquivariantAcyclicHistogramRecurrence
public import EquivariantReachableHistogramRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem numeric_acyclic_profile_value_at_selection (profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) (inventory : Nat → Nat) :
    acyclicInventoryProfileValue (numericCycleProfileVertexListing profile) (numericCycleProfileIndexListing profile)
      (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
      (numericCycleProfileAtlas profile) (fun index => index.fst) inventory
      ((numericCycleSelectionVectorLabels profile).forward selected) =
        numericSourceInventoryConvolution (numericCycleSelectedProfile profile selected)
          (numericCycleRemainderProfile profile selected) inventory := by
  rw [← numeric_cycle_prefix_selection_vector profile selected]
  have observed := acyclic_inventory_profile_value_at (numericCycleProfileVertexListing profile)
    (numericCycleProfileIndexListing profile) (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
    (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) (fun index => index.fst)
    (fun _ _ same => congrArg Fin.val same) inventory (numericCycleSelectionPredicate profile selected)
  have normalized := equivariant_source_inventory_convolution_numeric (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) (numericCycleSelectionMarks profile selected) inventory
  have profiles := numeric_source_inventory_convolution_profile_invariant
    (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
      (numericCycleSelectionMarks profile selected)) (numericCycleSelectedProfile profile selected)
    (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
      (numericCycleSelectionMarks profile selected)) (numericCycleRemainderProfile profile selected)
    (numeric_cycle_selection_actual_marked_profile profile selected) (numeric_cycle_selection_actual_unmarked_profile profile selected) inventory
  exact observed.trans (normalized.trans profiles)

theorem numeric_acyclic_multiplicity_vector_recurrence (profile : NumericCycleProfile) (inventory : Nat → Nat)
    (positive : 0 < numericCycleProfileWeight profile) :
    (numericEquivariantAcyclicTable profile inventory : Int) =
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        numericCycleSelectionBinomial profile selected *
          numericSourceInventoryConvolution (numericCycleSelectedProfile profile selected)
            (numericCycleRemainderProfile profile selected) inventory)).sum := by
  have recurrence := equivariant_acyclic_cycle_histogram_recurrence (numericCycleProfileVertexListing profile)
    (numericCycleProfileIndexListing profile) (finListing (profile.bound + 1)) (numericCycleProfilePermutation profile)
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile)
    (fun index => index.fst) (fun _ _ same => congrArg Fin.val same) inventory (numeric_cycle_profile_vertices_nonempty profile positive)
  exact recurrence.trans (numeric_cycle_vector_histogram_sum profile
    (acyclicInventoryProfileValue (numericCycleProfileVertexListing profile) (numericCycleProfileIndexListing profile)
      (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
      (numericCycleProfileAtlas profile) (fun index => index.fst) inventory)
    (fun selected => numericSourceInventoryConvolution (numericCycleSelectedProfile profile selected)
      (numericCycleRemainderProfile profile selected) inventory)
    (fun selected => numeric_acyclic_profile_value_at_selection profile selected inventory))

theorem numeric_reachable_profile_value_at_selection (pools profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) (inventory : Nat → Nat) :
    reachableInventoryProfileValue (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)
      (numericCycleProfileVertexListing profile) (numericCycleProfileIndexListing profile) (numericCycleProfilePermutation profile)
      (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile)
      (fun index => index.fst) inventory ((numericCycleSelectionVectorLabels profile).forward selected) =
        numericReachedInventoryConvolution pools (numericCycleSelectedProfile profile selected)
          (numericCycleRemainderProfile profile selected) inventory := by
  rw [← numeric_cycle_prefix_selection_vector profile selected]
  have observed := reachable_inventory_profile_value_at (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)
    (numericCycleProfileVertexListing profile) (numericCycleProfileIndexListing profile) (numericCycleProfilePermutation profile)
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile)
    (fun index => index.fst) (fun _ _ same => congrArg Fin.val same) inventory (numericCycleSelectionPredicate profile selected)
  have normalized := equivariant_reached_inventory_convolution_numeric (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) (numericCycleSelectionMarks profile selected) inventory
  have profiles := numeric_reached_inventory_convolution_profile_invariant
    (actualPermutationNumericProfile (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)) pools
    (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
      (numericCycleSelectionMarks profile selected)) (numericCycleSelectedProfile profile selected)
    (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
      (numericCycleSelectionMarks profile selected)) (numericCycleRemainderProfile profile selected)
    (numeric_cycle_profile_permutation_inventory pools) (numeric_cycle_selection_actual_marked_profile profile selected)
    (numeric_cycle_selection_actual_unmarked_profile profile selected) inventory
  exact observed.trans (normalized.trans profiles)

theorem numeric_reachable_multiplicity_vector_recurrence (pools profile : NumericCycleProfile) (inventory : Nat → Nat) :
    (numericEquivariantReachableTable pools profile inventory : Int) =
      (numericEquivariantAcyclicTable profile inventory : Int) * numericPoolInventoryKernel pools profile inventory -
        ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
          numericCycleSelectionBinomial profile selected *
            numericReachedInventoryConvolution pools (numericCycleSelectedProfile profile selected)
              (numericCycleRemainderProfile profile selected) inventory)).sum := by
  have recurrence := equivariant_reachable_cycle_histogram_recurrence (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)
    (numericCycleProfileVertexListing profile) (numericCycleProfileIndexListing profile) (finListing (profile.bound + 1))
    (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
    (numericCycleProfileAtlas profile) (fun index => index.fst) (fun _ _ same => congrArg Fin.val same) inventory
  have kernel := (actual_pool_inventory_kernel_numeric (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) inventory).trans
      (numeric_pool_inventory_kernel_profile_invariant
        (actualPermutationNumericProfile (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)) pools
        (actualPermutationNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)) profile
        (numeric_cycle_profile_permutation_inventory pools) (numeric_cycle_profile_permutation_inventory profile) inventory)
  rw [kernel] at recurrence
  have grouped := numeric_cycle_vector_histogram_sum profile
    (reachableInventoryProfileValue (numericCycleProfileVertexListing pools) (numericCycleProfilePermutation pools)
      (numericCycleProfileVertexListing profile) (numericCycleProfileIndexListing profile) (numericCycleProfilePermutation profile)
      (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile)
      (fun index => index.fst) inventory)
    (fun selected => numericReachedInventoryConvolution pools (numericCycleSelectedProfile profile selected)
      (numericCycleRemainderProfile profile selected) inventory)
    (fun selected => numeric_reachable_profile_value_at_selection pools profile selected inventory)
  exact recurrence.trans (congrArg (fun value : Int =>
    (numericEquivariantAcyclicTable profile inventory : Int) * numericPoolInventoryKernel pools profile inventory - value) grouped)

end ReducibleFlow.Formal

