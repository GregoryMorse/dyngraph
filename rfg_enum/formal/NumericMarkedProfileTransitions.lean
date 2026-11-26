module
public import NumericUnitPoolProfile

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReducibleFlow.Formal

def markedReachableProfileTransitionCell
    (acyclic reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (unmarked marked output : NumericCycleProfile) : Int :=
  acyclic unmarked marked output * poolInventoryKernelCell unitPoolNumericProfile (numericCycleProfileSum unmarked marked) output -
    ((numericCycleVectorArithmeticListing unmarked).elements.map (fun unmarkedVector =>
      numericCycleSelectionBinomial unmarked unmarkedVector *
        ((numericCycleVectorArithmeticListing marked).elements.map (fun markedVector =>
          numericCycleSelectionBinomial marked markedVector * guardedMarkedReachedInventoryConvolutionCell reachable acyclic
            (numericCycleSelectedProfile unmarked unmarkedVector) (numericCycleSelectedProfile marked markedVector)
            (numericCycleRemainderProfile unmarked unmarkedVector) (numericCycleRemainderProfile marked markedVector) output)).sum)).sum

theorem marked_reachable_profile_transition_cell_model (unmarked marked output : NumericCycleProfile) :
    markedReachableProfileTransitionCell
      (fun childUnmarked childMarked inventory => numericEquivariantMarkedAcyclicTable childUnmarked childMarked inventory.multiplicity)
      (fun childUnmarked childMarked inventory => numericEquivariantMarkedReachableTable childUnmarked childMarked inventory.multiplicity)
      unmarked marked output = numericEquivariantMarkedReachableTable unmarked marked output.multiplicity := by
  unfold markedReachableProfileTransitionCell
  rw [unit_pool_inventory_kernel_cell_model]
  have residual :
      ((numericCycleVectorArithmeticListing unmarked).elements.map (fun unmarkedVector =>
        numericCycleSelectionBinomial unmarked unmarkedVector *
          ((numericCycleVectorArithmeticListing marked).elements.map (fun markedVector =>
            numericCycleSelectionBinomial marked markedVector * guardedMarkedReachedInventoryConvolutionCell
              (fun childUnmarked childMarked inventory => numericEquivariantMarkedReachableTable childUnmarked childMarked inventory.multiplicity)
              (fun childUnmarked childMarked inventory => numericEquivariantMarkedAcyclicTable childUnmarked childMarked inventory.multiplicity)
              (numericCycleSelectedProfile unmarked unmarkedVector) (numericCycleSelectedProfile marked markedVector)
              (numericCycleRemainderProfile unmarked unmarkedVector) (numericCycleRemainderProfile marked markedVector) output)).sum)).sum =
      ((numericCycleVectorArithmeticListing unmarked).elements.map (fun unmarkedVector =>
        numericCycleSelectionBinomial unmarked unmarkedVector *
          ((numericCycleVectorArithmeticListing marked).elements.map (fun markedVector =>
            numericCycleSelectionBinomial marked markedVector * numericMarkedReachedInventoryConvolution
              (numericCycleSelectedProfile unmarked unmarkedVector) (numericCycleSelectedProfile marked markedVector)
              (numericCycleRemainderProfile unmarked unmarkedVector) (numericCycleRemainderProfile marked markedVector) output.multiplicity)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro unmarkedVector _
    apply congrArg (numericCycleSelectionBinomial unmarked unmarkedVector * ·)
    apply congrArg List.sum
    apply List.map_congr_left
    intro markedVector _
    rw [guarded_marked_reached_inventory_convolution_cell_model]
  rw [residual]
  exact (numeric_marked_reachable_arithmetic_vector_recurrence unmarked marked output.multiplicity).symm

theorem marked_reachable_profile_transition_cell_smaller_lookup (unmarked marked output : NumericCycleProfile)
    (firstAcyclic secondAcyclic firstReachable secondReachable :
      NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (acyclic : ∀ childUnmarked childMarked,
      numericCycleProfileWeight childUnmarked + numericCycleProfileWeight childMarked ≤
        numericCycleProfileWeight unmarked + numericCycleProfileWeight marked → ∀ inventory,
      firstAcyclic childUnmarked childMarked inventory = secondAcyclic childUnmarked childMarked inventory)
    (reachable : ∀ childUnmarked childMarked,
      numericCycleProfileWeight childUnmarked + numericCycleProfileWeight childMarked <
        numericCycleProfileWeight unmarked + numericCycleProfileWeight marked → ∀ inventory,
      firstReachable childUnmarked childMarked inventory = secondReachable childUnmarked childMarked inventory) :
    markedReachableProfileTransitionCell firstAcyclic firstReachable unmarked marked output =
      markedReachableProfileTransitionCell secondAcyclic secondReachable unmarked marked output := by
  unfold markedReachableProfileTransitionCell
  rw [acyclic unmarked marked (Nat.le_refl _) output]
  apply congrArg (fun residual : Int =>
    secondAcyclic unmarked marked output *
      poolInventoryKernelCell unitPoolNumericProfile (numericCycleProfileSum unmarked marked) output - residual)
  apply congrArg List.sum
  apply List.map_congr_left
  intro unmarkedVector _
  apply congrArg (numericCycleSelectionBinomial unmarked unmarkedVector * ·)
  apply congrArg List.sum
  apply List.map_congr_left
  intro markedVector _
  have unmarkedSplit := numeric_selection_profile_weight_split unmarked unmarkedVector
  have markedSplit := numeric_selection_profile_weight_split marked markedVector
  rw [guarded_marked_reached_inventory_convolution_smaller_lookup
    (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked)
    (numericCycleSelectedProfile unmarked unmarkedVector) (numericCycleSelectedProfile marked markedVector)
    (numericCycleRemainderProfile unmarked unmarkedVector) (numericCycleRemainderProfile marked markedVector) output
    (by omega) firstReachable secondReachable firstAcyclic secondAcyclic reachable acyclic]

end ReducibleFlow.Formal

