module
public import NumericMarkedProfileTransitions

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReducibleFlow.Formal

def markedReturnCoreProfileCell (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (unmarked marked : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked)
    (reachable unmarked marked)

theorem marked_return_core_profile_cell_model (unmarked marked : NumericCycleProfile) :
    markedReturnCoreProfileCell
      (fun childUnmarked childMarked inventory => numericEquivariantMarkedReachableTable childUnmarked childMarked inventory.multiplicity)
      unmarked marked = numericMarkedReturnCoreTable unmarked marked := by
  unfold markedReturnCoreProfileCell
  exact (arithmetic_profile_inventory_sum_model
    (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked)
    (numericEquivariantMarkedReachableTable unmarked marked)).trans
      (numeric_marked_return_core_arithmetic unmarked marked).symm

def fixedHeaderProfileTransitionCell
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (profile : NumericCycleProfile) : Nat :=
  Int.toNat (((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
    numericCycleSelectionBinomial profile vector *
      ((2 ^ numericCycleProfileCycleCount (numericCycleRemainderProfile profile vector) : Nat) *
        markedReturnCoreProfileCell reachable (numericCycleRemainderProfile profile vector)
          (numericCycleSelectedProfile profile vector)))).sum)

theorem fixed_header_profile_transition_cell_model (profile : NumericCycleProfile) :
    fixedHeaderProfileTransitionCell
      (fun childUnmarked childMarked inventory => numericEquivariantMarkedReachableTable childUnmarked childMarked inventory.multiplicity)
      profile = numericFixedHeaderTable profile := by
  unfold fixedHeaderProfileTransitionCell
  calc
    _ = Int.toNat (((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
      numericCycleSelectionBinomial profile vector *
        ((2 ^ numericCycleProfileCycleCount (numericCycleRemainderProfile profile vector) : Nat) *
          numericMarkedReturnCoreTable (numericCycleRemainderProfile profile vector)
            (numericCycleSelectedProfile profile vector)))).sum) := by
      apply congrArg Int.toNat
      apply congrArg List.sum
      apply List.map_congr_left
      intro vector _
      rw [marked_return_core_profile_cell_model]
    _ = _ := (congrArg Int.toNat (numeric_fixed_header_arithmetic_vector_recurrence profile)).symm

theorem fixed_header_profile_transition_cell_bounded_lookup (profile : NumericCycleProfile)
    (firstReachable secondReachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (reachable : ∀ unmarked marked,
      numericCycleProfileWeight unmarked + numericCycleProfileWeight marked ≤ numericCycleProfileWeight profile →
      ∀ inventory, firstReachable unmarked marked inventory = secondReachable unmarked marked inventory) :
    fixedHeaderProfileTransitionCell firstReachable profile = fixedHeaderProfileTransitionCell secondReachable profile := by
  apply congrArg Int.toNat
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  have core : markedReturnCoreProfileCell firstReachable (numericCycleRemainderProfile profile vector)
      (numericCycleSelectedProfile profile vector) =
      markedReturnCoreProfileCell secondReachable (numericCycleRemainderProfile profile vector)
        (numericCycleSelectedProfile profile vector) := by
    apply arithmetic_profile_inventory_sum_congr
    intro inventory _
    exact reachable (numericCycleRemainderProfile profile vector) (numericCycleSelectedProfile profile vector)
      (by have split := numeric_selection_profile_weight_split profile vector; omega) inventory
  rw [core]

end ReducibleFlow.Formal

