module
public import NumericFixedHeaderVectorRecurrences
public import NumericMarkedReachedInventoryConvolution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem numeric_marked_sink_coefficient_profile_invariant
    (firstUnmarked secondUnmarked firstMarked secondMarked : NumericCycleProfile)
    (sameUnmarked : firstUnmarked.multiplicity = secondUnmarked.multiplicity)
    (sameMarked : firstMarked.multiplicity = secondMarked.multiplicity)
    (inventory markedInventory unmarkedInventory : Nat → Nat) :
    numericMarkedSinkInventoryCoefficient firstUnmarked firstMarked inventory markedInventory unmarkedInventory =
      numericMarkedSinkInventoryCoefficient secondUnmarked secondMarked inventory markedInventory unmarkedInventory := by
  unfold numericMarkedSinkInventoryCoefficient
  rw [numeric_cycle_profile_weight_invariant firstUnmarked secondUnmarked sameUnmarked,
    numeric_cycle_profile_weight_invariant firstMarked secondMarked sameMarked, sameUnmarked]

theorem numeric_marked_sink_convolution_profile_invariant
    (firstUnmarked secondUnmarked firstMarked secondMarked : NumericCycleProfile)
    (sameUnmarked : firstUnmarked.multiplicity = secondUnmarked.multiplicity)
    (sameMarked : firstMarked.multiplicity = secondMarked.multiplicity) (inventory : Nat → Nat) :
    numericMarkedSinkInventoryConvolution firstUnmarked firstMarked inventory =
      numericMarkedSinkInventoryConvolution secondUnmarked secondMarked inventory := by
  let firstWeight := fun markedInventory unmarkedInventory : Nat → Nat =>
    (numericEquivariantBlockTable firstMarked markedInventory : Int) *
      (numericEquivariantAcyclicTable firstUnmarked unmarkedInventory : Int) *
        numericMarkedSinkInventoryCoefficient firstUnmarked firstMarked inventory markedInventory unmarkedInventory
  let secondWeight := fun markedInventory unmarkedInventory : Nat → Nat =>
    (numericEquivariantBlockTable secondMarked markedInventory : Int) *
      (numericEquivariantAcyclicTable secondUnmarked unmarkedInventory : Int) *
        numericMarkedSinkInventoryCoefficient secondUnmarked secondMarked inventory markedInventory unmarkedInventory
  have terms : ∀ markedInventory unmarkedInventory, firstWeight markedInventory unmarkedInventory =
      secondWeight markedInventory unmarkedInventory := by
    intro markedInventory unmarkedInventory
    dsimp only [firstWeight, secondWeight]
    have marked := congrArg (fun count : Nat => (count : Int))
      (numeric_equivariant_block_table_profile_invariant firstMarked secondMarked sameMarked markedInventory)
    have unmarked := congrArg (fun count : Nat => (count : Int))
      (numeric_equivariant_acyclic_table_profile_invariant firstUnmarked secondUnmarked sameUnmarked unmarkedInventory)
    have coefficient := numeric_marked_sink_coefficient_profile_invariant
      firstUnmarked secondUnmarked firstMarked secondMarked sameUnmarked sameMarked inventory markedInventory unmarkedInventory
    exact congr (congrArg Int.mul (congr (congrArg Int.mul marked) unmarked)) coefficient
  have inner : ∀ markedInventory, numericInventorySum firstUnmarked (firstWeight markedInventory) =
      numericInventorySum secondUnmarked (secondWeight markedInventory) := by
    intro markedInventory
    exact (congrArg (numericInventorySum firstUnmarked) (funext (terms markedInventory))).trans
      (numeric_inventory_sum_profile_invariant firstUnmarked secondUnmarked sameUnmarked (secondWeight markedInventory))
  exact (congrArg (numericInventorySum firstMarked) (funext inner)).trans
    (numeric_inventory_sum_profile_invariant firstMarked secondMarked sameMarked
      (fun markedInventory => numericInventorySum secondUnmarked (secondWeight markedInventory)))

theorem numeric_marked_acyclic_profile_recurrence (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) :
    numericEquivariantMarkedAcyclicTable unmarked marked inventory =
      numericMarkedSinkInventoryConvolution unmarked marked inventory := by
  let vertices := numericMarkedProfileVertexListing unmarked marked
  let permutation := numericMarkedProfilePermutation unmarked marked
  let marks := numericMarkedProfileMarks unmarked marked
  have sameUnmarked : (actualUnmarkedNumericProfile vertices permutation marks).multiplicity = unmarked.multiplicity :=
    numeric_marked_profile_unmarked_inventory unmarked marked
  have sameMarked : (actualMarkedNumericProfile vertices permutation marks).multiplicity = marked.multiplicity :=
    numeric_marked_profile_marked_inventory unmarked marked
  have table := numeric_equivariant_marked_acyclic_table_profile_invariant
    (actualUnmarkedNumericProfile vertices permutation marks) unmarked
    (actualMarkedNumericProfile vertices permutation marks) marked sameUnmarked sameMarked inventory
  have recurrence := actual_numeric_marked_sink_inventory_recurrence vertices permutation marks inventory
  have convolution := numeric_marked_sink_convolution_profile_invariant
    (actualUnmarkedNumericProfile vertices permutation marks) unmarked
    (actualMarkedNumericProfile vertices permutation marks) marked sameUnmarked sameMarked inventory
  exact table.symm.trans (recurrence.trans convolution)

theorem numeric_marked_reached_coefficient_profile_invariant
    (firstLeftUnmarked secondLeftUnmarked firstLeftMarked secondLeftMarked
      firstRightUnmarked secondRightUnmarked firstRightMarked secondRightMarked : NumericCycleProfile)
    (sameLeftUnmarked : firstLeftUnmarked.multiplicity = secondLeftUnmarked.multiplicity)
    (sameLeftMarked : firstLeftMarked.multiplicity = secondLeftMarked.multiplicity)
    (sameRightUnmarked : firstRightUnmarked.multiplicity = secondRightUnmarked.multiplicity)
    (sameRightMarked : firstRightMarked.multiplicity = secondRightMarked.multiplicity)
    (inventory leftInventory rightInventory : Nat → Nat) :
    numericMarkedReachedInventoryCoefficient firstLeftUnmarked firstLeftMarked firstRightUnmarked firstRightMarked
        inventory leftInventory rightInventory =
      numericMarkedReachedInventoryCoefficient secondLeftUnmarked secondLeftMarked secondRightUnmarked secondRightMarked
        inventory leftInventory rightInventory := by
  unfold numericMarkedReachedInventoryCoefficient
  rw [numeric_cycle_profile_weight_invariant firstLeftUnmarked secondLeftUnmarked sameLeftUnmarked,
    numeric_cycle_profile_weight_invariant firstLeftMarked secondLeftMarked sameLeftMarked,
    numeric_cycle_profile_weight_invariant firstRightUnmarked secondRightUnmarked sameRightUnmarked,
    numeric_cycle_profile_weight_invariant firstRightMarked secondRightMarked sameRightMarked, sameRightUnmarked]

theorem numeric_marked_reached_convolution_profile_invariant
    (firstLeftUnmarked secondLeftUnmarked firstLeftMarked secondLeftMarked
      firstRightUnmarked secondRightUnmarked firstRightMarked secondRightMarked : NumericCycleProfile)
    (sameLeftUnmarked : firstLeftUnmarked.multiplicity = secondLeftUnmarked.multiplicity)
    (sameLeftMarked : firstLeftMarked.multiplicity = secondLeftMarked.multiplicity)
    (sameRightUnmarked : firstRightUnmarked.multiplicity = secondRightUnmarked.multiplicity)
    (sameRightMarked : firstRightMarked.multiplicity = secondRightMarked.multiplicity) (inventory : Nat → Nat) :
    numericMarkedReachedInventoryConvolution firstLeftUnmarked firstLeftMarked firstRightUnmarked firstRightMarked inventory =
      numericMarkedReachedInventoryConvolution secondLeftUnmarked secondLeftMarked secondRightUnmarked secondRightMarked inventory := by
  let firstWeight := fun leftInventory rightInventory : Nat → Nat =>
    numericEquivariantMarkedReachableTable firstLeftUnmarked firstLeftMarked leftInventory *
      numericEquivariantMarkedAcyclicTable firstRightUnmarked firstRightMarked rightInventory *
        numericMarkedReachedInventoryCoefficient firstLeftUnmarked firstLeftMarked firstRightUnmarked firstRightMarked
          inventory leftInventory rightInventory
  let secondWeight := fun leftInventory rightInventory : Nat → Nat =>
    numericEquivariantMarkedReachableTable secondLeftUnmarked secondLeftMarked leftInventory *
      numericEquivariantMarkedAcyclicTable secondRightUnmarked secondRightMarked rightInventory *
        numericMarkedReachedInventoryCoefficient secondLeftUnmarked secondLeftMarked secondRightUnmarked secondRightMarked
          inventory leftInventory rightInventory
  have terms : ∀ leftInventory rightInventory, firstWeight leftInventory rightInventory = secondWeight leftInventory rightInventory := by
    intro leftInventory rightInventory
    dsimp only [firstWeight, secondWeight]
    have left := numeric_equivariant_marked_reachable_table_profile_invariant
      firstLeftUnmarked secondLeftUnmarked firstLeftMarked secondLeftMarked sameLeftUnmarked sameLeftMarked leftInventory
    have right := numeric_equivariant_marked_acyclic_table_profile_invariant
      firstRightUnmarked secondRightUnmarked firstRightMarked secondRightMarked sameRightUnmarked sameRightMarked rightInventory
    have coefficient := numeric_marked_reached_coefficient_profile_invariant
      firstLeftUnmarked secondLeftUnmarked firstLeftMarked secondLeftMarked
      firstRightUnmarked secondRightUnmarked firstRightMarked secondRightMarked
      sameLeftUnmarked sameLeftMarked sameRightUnmarked sameRightMarked inventory leftInventory rightInventory
    rw [left, right, coefficient]
  have inner : ∀ leftInventory,
      numericMarkedSaturatedInventorySum firstRightUnmarked firstRightMarked (firstWeight leftInventory) =
        numericMarkedSaturatedInventorySum secondRightUnmarked secondRightMarked (secondWeight leftInventory) := by
    intro leftInventory
    exact (congrArg (numericMarkedSaturatedInventorySum firstRightUnmarked firstRightMarked) (funext (terms leftInventory))).trans
      (numeric_marked_saturated_inventory_sum_profile_invariant
        firstRightUnmarked secondRightUnmarked firstRightMarked secondRightMarked sameRightUnmarked sameRightMarked
        (secondWeight leftInventory))
  change numericMarkedSaturatedInventorySum firstLeftUnmarked firstLeftMarked
    (fun leftInventory => numericMarkedSaturatedInventorySum firstRightUnmarked firstRightMarked (firstWeight leftInventory)) =
      numericMarkedSaturatedInventorySum secondLeftUnmarked secondLeftMarked
        (fun leftInventory => numericMarkedSaturatedInventorySum secondRightUnmarked secondRightMarked (secondWeight leftInventory))
  exact (congrArg (numericMarkedSaturatedInventorySum firstLeftUnmarked firstLeftMarked) (funext inner)).trans
    (numeric_marked_saturated_inventory_sum_profile_invariant
      firstLeftUnmarked secondLeftUnmarked firstLeftMarked secondLeftMarked sameLeftUnmarked sameLeftMarked
      (fun leftInventory => numericMarkedSaturatedInventorySum secondRightUnmarked secondRightMarked (secondWeight leftInventory)))

end ReducibleFlow.Formal

