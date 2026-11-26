module
public import NumericFiniteConvolutionCells

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def guardedSourceInventoryConvolutionCell
    (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (selected remainder output : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight selected = 0 then 0 else
    sourceInventoryConvolutionCell blocks acyclic selected remainder output

def guardedReachedInventoryConvolutionCell
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (pools selected remainder output : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    reachedInventoryConvolutionCell reachable acyclic pools selected remainder output

def guardedMarkedReachedInventoryConvolutionCell
    (reachable acyclic : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (leftUnmarked leftMarked rightUnmarked rightMarked output : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked = 0 then 0 else
    markedReachedInventoryConvolutionCell reachable acyclic leftUnmarked leftMarked rightUnmarked rightMarked output

theorem numeric_marked_reached_convolution_zero_remainder
    (leftUnmarked leftMarked rightUnmarked rightMarked : NumericCycleProfile)
    (empty : numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked = 0)
    (inventory : Nat → Nat) :
    numericMarkedReachedInventoryConvolution leftUnmarked leftMarked rightUnmarked rightMarked inventory = 0 := by
  rw [numeric_marked_reached_inventory_convolution_arithmetic]
  apply arithmetic_inventory_sum_pointwise_zero
  intro left
  apply arithmetic_inventory_sum_pointwise_zero
  intro right
  unfold numericMarkedReachedInventoryCoefficient
  rw [if_pos empty, Int.mul_zero]

theorem guarded_source_inventory_convolution_cell_model (selected remainder output : NumericCycleProfile) :
    guardedSourceInventoryConvolutionCell
      (fun profile inventory => numericEquivariantBlockTable profile inventory.multiplicity)
      (fun profile inventory => numericEquivariantAcyclicTable profile inventory.multiplicity)
      selected remainder output = numericSourceInventoryConvolution selected remainder output.multiplicity := by
  unfold guardedSourceInventoryConvolutionCell
  by_cases empty : numericCycleProfileWeight selected = 0
  · rw [if_pos empty, numeric_source_convolution_empty_selected selected remainder empty]
  · rw [if_neg empty]
    exact source_inventory_convolution_cell_model selected remainder output

theorem guarded_reached_inventory_convolution_cell_model (pools selected remainder output : NumericCycleProfile) :
    guardedReachedInventoryConvolutionCell
      (fun pool profile inventory => numericEquivariantReachableTable pool profile inventory.multiplicity)
      (fun profile inventory => numericEquivariantAcyclicTable profile inventory.multiplicity)
      pools selected remainder output = numericReachedInventoryConvolution pools selected remainder output.multiplicity := by
  unfold guardedReachedInventoryConvolutionCell
  by_cases empty : numericCycleProfileWeight remainder = 0
  · rw [if_pos empty, numeric_reached_convolution_full_selected pools selected remainder empty]
  · rw [if_neg empty]
    exact reached_inventory_convolution_cell_model pools selected remainder output

theorem guarded_marked_reached_inventory_convolution_cell_model
    (leftUnmarked leftMarked rightUnmarked rightMarked output : NumericCycleProfile) :
    guardedMarkedReachedInventoryConvolutionCell
      (fun unmarked marked inventory => numericEquivariantMarkedReachableTable unmarked marked inventory.multiplicity)
      (fun unmarked marked inventory => numericEquivariantMarkedAcyclicTable unmarked marked inventory.multiplicity)
      leftUnmarked leftMarked rightUnmarked rightMarked output =
        numericMarkedReachedInventoryConvolution leftUnmarked leftMarked rightUnmarked rightMarked output.multiplicity := by
  unfold guardedMarkedReachedInventoryConvolutionCell
  by_cases empty : numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked = 0
  · rw [if_pos empty, numeric_marked_reached_convolution_zero_remainder
      leftUnmarked leftMarked rightUnmarked rightMarked empty]
  · rw [if_neg empty]
    exact marked_reached_inventory_convolution_cell_model leftUnmarked leftMarked rightUnmarked rightMarked output

theorem guarded_source_inventory_convolution_smaller_lookup (parentWeight : Nat)
    (selected remainder output : NumericCycleProfile)
    (split : numericCycleProfileWeight selected + numericCycleProfileWeight remainder = parentWeight)
    (firstBlock secondBlock firstAcyclic secondAcyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (blocks : ∀ child, numericCycleProfileWeight child ≤ parentWeight → ∀ inventory,
      firstBlock child inventory = secondBlock child inventory)
    (acyclic : ∀ child, numericCycleProfileWeight child < parentWeight → ∀ inventory,
      firstAcyclic child inventory = secondAcyclic child inventory) :
    guardedSourceInventoryConvolutionCell firstBlock firstAcyclic selected remainder output =
      guardedSourceInventoryConvolutionCell secondBlock secondAcyclic selected remainder output := by
  unfold guardedSourceInventoryConvolutionCell
  by_cases empty : numericCycleProfileWeight selected = 0
  · rw [if_pos empty, if_pos empty]
  · rw [if_neg empty, if_neg empty]
    unfold sourceInventoryConvolutionCell
    apply arithmetic_profile_inventory_sum_congr
    intro left _
    apply arithmetic_profile_inventory_sum_congr
    intro right _
    rw [blocks selected (by omega) left, acyclic remainder (by omega) right]

theorem guarded_reached_inventory_convolution_smaller_lookup (parentWeight : Nat)
    (pools selected remainder output : NumericCycleProfile)
    (split : numericCycleProfileWeight selected + numericCycleProfileWeight remainder = parentWeight)
    (firstReachable secondReachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (firstAcyclic secondAcyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (reachable : ∀ child, numericCycleProfileWeight child < parentWeight → ∀ inventory,
      firstReachable pools child inventory = secondReachable pools child inventory)
    (acyclic : ∀ child, numericCycleProfileWeight child ≤ parentWeight → ∀ inventory,
      firstAcyclic child inventory = secondAcyclic child inventory) :
    guardedReachedInventoryConvolutionCell firstReachable firstAcyclic pools selected remainder output =
      guardedReachedInventoryConvolutionCell secondReachable secondAcyclic pools selected remainder output := by
  unfold guardedReachedInventoryConvolutionCell
  by_cases empty : numericCycleProfileWeight remainder = 0
  · rw [if_pos empty, if_pos empty]
  · rw [if_neg empty, if_neg empty]
    unfold reachedInventoryConvolutionCell
    apply arithmetic_profile_inventory_sum_congr
    intro left _
    apply arithmetic_profile_inventory_sum_congr
    intro right _
    rw [reachable selected (by omega) left, acyclic remainder (by omega) right]

theorem marked_sink_inventory_convolution_bounded_lookup
    (unmarked marked output : NumericCycleProfile)
    (firstBlock secondBlock firstAcyclic secondAcyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (blocks : ∀ child, numericCycleProfileWeight child ≤ numericCycleProfileWeight unmarked + numericCycleProfileWeight marked →
      ∀ inventory, firstBlock child inventory = secondBlock child inventory)
    (acyclic : ∀ child, numericCycleProfileWeight child ≤ numericCycleProfileWeight unmarked + numericCycleProfileWeight marked →
      ∀ inventory, firstAcyclic child inventory = secondAcyclic child inventory) :
    markedSinkInventoryConvolutionCell firstBlock firstAcyclic unmarked marked output =
      markedSinkInventoryConvolutionCell secondBlock secondAcyclic unmarked marked output := by
  unfold markedSinkInventoryConvolutionCell
  apply arithmetic_profile_inventory_sum_congr
  intro left _
  apply arithmetic_profile_inventory_sum_congr
  intro right _
  rw [blocks marked (by omega) left, acyclic unmarked (by omega) right]

theorem guarded_marked_reached_inventory_convolution_smaller_lookup (parentWeight : Nat)
    (leftUnmarked leftMarked rightUnmarked rightMarked output : NumericCycleProfile)
    (split : numericCycleProfileWeight leftUnmarked + numericCycleProfileWeight leftMarked +
      (numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked) = parentWeight)
    (firstReachable secondReachable firstAcyclic secondAcyclic :
      NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (reachable : ∀ unmarked marked, numericCycleProfileWeight unmarked + numericCycleProfileWeight marked < parentWeight →
      ∀ inventory, firstReachable unmarked marked inventory = secondReachable unmarked marked inventory)
    (acyclic : ∀ unmarked marked, numericCycleProfileWeight unmarked + numericCycleProfileWeight marked ≤ parentWeight →
      ∀ inventory, firstAcyclic unmarked marked inventory = secondAcyclic unmarked marked inventory) :
    guardedMarkedReachedInventoryConvolutionCell firstReachable firstAcyclic leftUnmarked leftMarked rightUnmarked rightMarked output =
      guardedMarkedReachedInventoryConvolutionCell secondReachable secondAcyclic leftUnmarked leftMarked rightUnmarked rightMarked output := by
  unfold guardedMarkedReachedInventoryConvolutionCell
  by_cases empty : numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked = 0
  · rw [if_pos empty, if_pos empty]
  · rw [if_neg empty, if_neg empty]
    unfold markedReachedInventoryConvolutionCell
    apply arithmetic_profile_inventory_sum_congr
    intro left _
    apply arithmetic_profile_inventory_sum_congr
    intro right _
    rw [reachable leftUnmarked leftMarked (by omega) left, acyclic rightUnmarked rightMarked (by omega) right]

end ReducibleFlow.Formal

