module
public import NumericFiniteInventoryEquality

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def sourceInventoryCoefficientCell (selected remainder output left right : NumericCycleProfile) : Int :=
  if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true then
    nonemptySourceSign (NatPrefixSum (numericCycleProfileWeight selected + 1) left.multiplicity) *
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight selected) (numericCycleProfileWeight remainder)
        selected.multiplicity right.multiplicity : Nat)
  else 0

def reachedInventoryCoefficientCell (selected remainder output left right : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true then
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight remainder) (numericCycleProfileWeight selected)
        remainder.multiplicity left.multiplicity : Nat)
    else 0

def markedSinkInventoryCoefficientCell (unmarked marked output left right : NumericCycleProfile) : Int :=
  if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true then
    AlternatingSign (NatPrefixSum (numericCycleProfileWeight marked + 1) left.multiplicity) *
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight unmarked) (numericCycleProfileWeight marked)
        unmarked.multiplicity left.multiplicity : Nat)
  else 0

def markedReachedInventoryCoefficientCell
    (leftUnmarked leftMarked rightUnmarked rightMarked output left right : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked = 0 then 0 else
    if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true then
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight rightUnmarked)
        (numericCycleProfileWeight leftUnmarked + numericCycleProfileWeight leftMarked)
        rightUnmarked.multiplicity left.multiplicity : Nat)
    else 0

theorem source_inventory_coefficient_cell_model (selected remainder output left right : NumericCycleProfile) :
    sourceInventoryCoefficientCell selected remainder output left right =
      numericSourceInventoryCoefficient selected remainder output.multiplicity left.multiplicity right.multiplicity := by
  unfold sourceInventoryCoefficientCell numericSourceInventoryCoefficient
  by_cases same : addOrbitInventories left.multiplicity right.multiplicity = output.multiplicity
  · have check := (numeric_cycle_inventory_equal_sum_iff left right output).mpr same
    rw [if_pos check, if_pos same]
  · have check : numericCycleInventoryEqual (numericCycleProfileSum left right) output ≠ true :=
      fun equal => same ((numeric_cycle_inventory_equal_sum_iff left right output).mp equal)
    rw [if_neg check, if_neg same]

theorem reached_inventory_coefficient_cell_model (selected remainder output left right : NumericCycleProfile) :
    reachedInventoryCoefficientCell selected remainder output left right =
      numericReachedInventoryCoefficient selected remainder output.multiplicity left.multiplicity right.multiplicity := by
  unfold reachedInventoryCoefficientCell numericReachedInventoryCoefficient
  by_cases empty : numericCycleProfileWeight remainder = 0
  · rw [if_pos empty, if_pos empty]
  · rw [if_neg empty, if_neg empty]
    by_cases same : addOrbitInventories left.multiplicity right.multiplicity = output.multiplicity
    · have check := (numeric_cycle_inventory_equal_sum_iff left right output).mpr same
      rw [if_pos check, if_pos same]
    · have check : numericCycleInventoryEqual (numericCycleProfileSum left right) output ≠ true :=
        fun equal => same ((numeric_cycle_inventory_equal_sum_iff left right output).mp equal)
      rw [if_neg check, if_neg same]

theorem marked_sink_inventory_coefficient_cell_model (unmarked marked output left right : NumericCycleProfile) :
    markedSinkInventoryCoefficientCell unmarked marked output left right =
      numericMarkedSinkInventoryCoefficient unmarked marked output.multiplicity left.multiplicity right.multiplicity := by
  unfold markedSinkInventoryCoefficientCell numericMarkedSinkInventoryCoefficient
  by_cases same : addOrbitInventories left.multiplicity right.multiplicity = output.multiplicity
  · have check := (numeric_cycle_inventory_equal_sum_iff left right output).mpr same
    rw [if_pos check, if_pos same]
  · have check : numericCycleInventoryEqual (numericCycleProfileSum left right) output ≠ true :=
      fun equal => same ((numeric_cycle_inventory_equal_sum_iff left right output).mp equal)
    rw [if_neg check, if_neg same]

theorem marked_reached_inventory_coefficient_cell_model
    (leftUnmarked leftMarked rightUnmarked rightMarked output left right : NumericCycleProfile) :
    markedReachedInventoryCoefficientCell leftUnmarked leftMarked rightUnmarked rightMarked output left right =
      numericMarkedReachedInventoryCoefficient leftUnmarked leftMarked rightUnmarked rightMarked
        output.multiplicity left.multiplicity right.multiplicity := by
  unfold markedReachedInventoryCoefficientCell numericMarkedReachedInventoryCoefficient
  by_cases empty : numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked = 0
  · rw [if_pos empty, if_pos empty]
  · rw [if_neg empty, if_neg empty]
    by_cases same : addOrbitInventories left.multiplicity right.multiplicity = output.multiplicity
    · have check := (numeric_cycle_inventory_equal_sum_iff left right output).mpr same
      rw [if_pos check, if_pos same]
    · have check : numericCycleInventoryEqual (numericCycleProfileSum left right) output ≠ true :=
        fun equal => same ((numeric_cycle_inventory_equal_sum_iff left right output).mp equal)
      rw [if_neg check, if_neg same]

theorem reached_inventory_coefficient_cell_empty (selected remainder output left right : NumericCycleProfile)
    (empty : numericCycleProfileWeight remainder = 0) :
    reachedInventoryCoefficientCell selected remainder output left right = 0 := by
  simp [reachedInventoryCoefficientCell, empty]

theorem marked_reached_inventory_coefficient_cell_empty
    (leftUnmarked leftMarked rightUnmarked rightMarked output left right : NumericCycleProfile)
    (empty : numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked = 0) :
    markedReachedInventoryCoefficientCell leftUnmarked leftMarked rightUnmarked rightMarked output left right = 0 := by
  simp [markedReachedInventoryCoefficientCell, empty]

end ReducibleFlow.Formal

