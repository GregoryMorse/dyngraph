module
public import NumericAutomaticBlockTransition
public import NumericArithmeticVectorRecurrences

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def acyclicProfileTransitionCell (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (profile output : NumericCycleProfile) : Nat :=
  if numericCycleProfileWeight profile = 0 then emptyInventoryCoefficientCell output else
    Int.toNat (((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
      numericCycleSelectionBinomial profile vector * guardedSourceInventoryConvolutionCell blocks acyclic
        (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) output)).sum)

def reachableProfileTransitionCell (acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools profile output : NumericCycleProfile) : Nat :=
  Int.toNat ((acyclic profile output : Int) * poolInventoryKernelCell pools profile output -
    ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
      numericCycleSelectionBinomial profile vector * guardedReachedInventoryConvolutionCell reachable acyclic
        pools (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) output)).sum)

def markedAcyclicProfileTransitionCell (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (unmarked marked output : NumericCycleProfile) : Int :=
  markedSinkInventoryConvolutionCell blocks acyclic unmarked marked output

theorem acyclic_profile_transition_cell_model (profile output : NumericCycleProfile) :
    acyclicProfileTransitionCell
      (fun child inventory => numericEquivariantBlockTable child inventory.multiplicity)
      (fun child inventory => numericEquivariantAcyclicTable child inventory.multiplicity) profile output =
        numericEquivariantAcyclicTable profile output.multiplicity := by
  unfold acyclicProfileTransitionCell
  by_cases empty : numericCycleProfileWeight profile = 0
  · rw [if_pos empty, empty_inventory_coefficient_cell_model,
      numeric_equivariant_acyclic_table_empty profile empty]
  · rw [if_neg empty]
    calc
      _ = Int.toNat (((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        numericCycleSelectionBinomial profile vector * numericSourceInventoryConvolution
          (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) output.multiplicity)).sum) := by
        apply congrArg Int.toNat
        apply congrArg List.sum
        apply List.map_congr_left
        intro vector _
        rw [guarded_source_inventory_convolution_cell_model]
      _ = _ := (congrArg Int.toNat
        (numeric_acyclic_arithmetic_vector_recurrence profile output.multiplicity (by omega))).symm

theorem reachable_profile_transition_cell_model (pools profile output : NumericCycleProfile) :
    reachableProfileTransitionCell
      (fun child inventory => numericEquivariantAcyclicTable child inventory.multiplicity)
      (fun pool child inventory => numericEquivariantReachableTable pool child inventory.multiplicity)
      pools profile output = numericEquivariantReachableTable pools profile output.multiplicity := by
  unfold reachableProfileTransitionCell
  rw [pool_inventory_kernel_cell_model]
  have residual :
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        numericCycleSelectionBinomial profile vector * guardedReachedInventoryConvolutionCell
          (fun pool child inventory => numericEquivariantReachableTable pool child inventory.multiplicity)
          (fun child inventory => numericEquivariantAcyclicTable child inventory.multiplicity)
          pools (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) output)).sum =
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        numericCycleSelectionBinomial profile vector * numericReachedInventoryConvolution
          pools (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) output.multiplicity)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro vector _
    rw [guarded_reached_inventory_convolution_cell_model]
  rw [residual]
  exact (congrArg Int.toNat (numeric_reachable_arithmetic_vector_recurrence pools profile output.multiplicity)).symm

theorem marked_acyclic_profile_transition_cell_model (unmarked marked output : NumericCycleProfile) :
    markedAcyclicProfileTransitionCell
      (fun child inventory => numericEquivariantBlockTable child inventory.multiplicity)
      (fun child inventory => numericEquivariantAcyclicTable child inventory.multiplicity) unmarked marked output =
        numericEquivariantMarkedAcyclicTable unmarked marked output.multiplicity :=
  (marked_sink_inventory_convolution_cell_model unmarked marked output).trans
    (numeric_marked_acyclic_profile_recurrence unmarked marked output.multiplicity).symm

theorem acyclic_profile_transition_cell_smaller_lookup (profile output : NumericCycleProfile)
    (firstBlock secondBlock firstAcyclic secondAcyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (blocks : ∀ child, numericCycleProfileWeight child ≤ numericCycleProfileWeight profile → ∀ inventory,
      firstBlock child inventory = secondBlock child inventory)
    (acyclic : ∀ child, numericCycleProfileWeight child < numericCycleProfileWeight profile → ∀ inventory,
      firstAcyclic child inventory = secondAcyclic child inventory) :
    acyclicProfileTransitionCell firstBlock firstAcyclic profile output =
      acyclicProfileTransitionCell secondBlock secondAcyclic profile output := by
  unfold acyclicProfileTransitionCell
  by_cases empty : numericCycleProfileWeight profile = 0
  · rw [if_pos empty, if_pos empty]
  · rw [if_neg empty, if_neg empty]
    apply congrArg Int.toNat
    apply congrArg List.sum
    apply List.map_congr_left
    intro vector _
    rw [guarded_source_inventory_convolution_smaller_lookup (numericCycleProfileWeight profile)
      (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) output
      (numeric_selection_profile_weight_split profile vector)
      firstBlock secondBlock firstAcyclic secondAcyclic blocks acyclic]

theorem reachable_profile_transition_cell_smaller_lookup (pools profile output : NumericCycleProfile)
    (firstAcyclic secondAcyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (firstReachable secondReachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (acyclic : ∀ child, numericCycleProfileWeight child ≤ numericCycleProfileWeight profile → ∀ inventory,
      firstAcyclic child inventory = secondAcyclic child inventory)
    (reachable : ∀ child, numericCycleProfileWeight child < numericCycleProfileWeight profile → ∀ inventory,
      firstReachable pools child inventory = secondReachable pools child inventory) :
    reachableProfileTransitionCell firstAcyclic firstReachable pools profile output =
      reachableProfileTransitionCell secondAcyclic secondReachable pools profile output := by
  unfold reachableProfileTransitionCell
  rw [acyclic profile (Nat.le_refl _) output]
  apply congrArg Int.toNat
  apply congrArg (fun residual : Int =>
    (secondAcyclic profile output : Int) * poolInventoryKernelCell pools profile output - residual)
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  rw [guarded_reached_inventory_convolution_smaller_lookup (numericCycleProfileWeight profile)
    pools (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) output
    (numeric_selection_profile_weight_split profile vector)
    firstReachable secondReachable firstAcyclic secondAcyclic reachable acyclic]

theorem marked_acyclic_profile_transition_cell_bounded_lookup (unmarked marked output : NumericCycleProfile)
    (firstBlock secondBlock firstAcyclic secondAcyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (blocks : ∀ child, numericCycleProfileWeight child ≤ numericCycleProfileWeight unmarked + numericCycleProfileWeight marked →
      ∀ inventory, firstBlock child inventory = secondBlock child inventory)
    (acyclic : ∀ child, numericCycleProfileWeight child ≤ numericCycleProfileWeight unmarked + numericCycleProfileWeight marked →
      ∀ inventory, firstAcyclic child inventory = secondAcyclic child inventory) :
    markedAcyclicProfileTransitionCell firstBlock firstAcyclic unmarked marked output =
      markedAcyclicProfileTransitionCell secondBlock secondAcyclic unmarked marked output :=
  marked_sink_inventory_convolution_bounded_lookup unmarked marked output
    firstBlock secondBlock firstAcyclic secondAcyclic blocks acyclic

end ReducibleFlow.Formal

