module
public import NumericCoReachSinkBoundaries
public import NumericFiniteConvolutionCells

@[expose] public section

/-! Executable finite E/A coefficient and convolution cells, with exact
support conversion and a guard before every recursive E lookup. -/
namespace ReducibleFlow.Formal

def coreachedInventoryCoefficientCell (remainder output left right : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true then 1 else 0

theorem coreached_inventory_coefficient_cell_model (selected remainder output left right : NumericCycleProfile) :
    coreachedInventoryCoefficientCell remainder output left right =
      numericCoReachedInventoryCoefficient selected remainder output.multiplicity left.multiplicity right.multiplicity := by
  unfold coreachedInventoryCoefficientCell numericCoReachedInventoryCoefficient
  by_cases empty : numericCycleProfileWeight remainder = 0
  · rw [ite_eq_left empty, ite_eq_left empty]
  · rw [ite_eq_right empty, ite_eq_right empty]
    by_cases same : addOrbitInventories left.multiplicity right.multiplicity = output.multiplicity
    · rw [ite_eq_left ((numeric_cycle_inventory_equal_sum_iff left right output).mpr same), ite_eq_left same]
    · rw [ite_eq_right (fun equal => same ((numeric_cycle_inventory_equal_sum_iff left right output).mp equal)), ite_eq_right same]

theorem numeric_coreached_inventory_convolution_arithmetic (pools selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) :
    numericCoReachedInventoryConvolution pools selected remainder inventory =
      arithmeticInventorySum (numericCycleProfileWeight selected) (fun left =>
        arithmeticInventorySum (numericCycleProfileWeight remainder) (fun right =>
          (numericEquivariantCoReachSinkTable pools selected left : Int) *
            (numericEquivariantReachableTable (numericCycleProfileSum pools selected) remainder right : Int) *
              numericCoReachedInventoryCoefficient selected remainder inventory left right)) := by
  unfold numericCoReachedInventoryConvolution
  apply numeric_inventory_pair_sum_arithmetic
  · intro left right outside
    rw [numeric_equivariant_coreach_sink_table_outside_support pools selected left outside,
      Int.natCast_zero, Int.zero_mul, Int.zero_mul]
  · intro left right outside
    rw [numeric_equivariant_reachable_table_outside_support (numericCycleProfileSum pools selected) remainder right outside,
      Int.natCast_zero, Int.mul_zero, Int.zero_mul]

def coreachedInventoryConvolutionCell
    (coreached reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools selected remainder output : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight selected) (fun left =>
    arithmeticProfileInventorySum (numericCycleProfileWeight remainder) (fun right =>
      (coreached pools selected left : Int) *
        (reachable (numericCycleProfileSum pools selected) remainder right : Int) *
          coreachedInventoryCoefficientCell remainder output left right))

theorem coreached_inventory_convolution_cell_model (pools selected remainder output : NumericCycleProfile) :
    coreachedInventoryConvolutionCell
      (fun pool profile inventory => numericEquivariantCoReachSinkTable pool profile inventory.multiplicity)
      (fun pool profile inventory => numericEquivariantReachableTable pool profile inventory.multiplicity)
      pools selected remainder output = numericCoReachedInventoryConvolution pools selected remainder output.multiplicity := by
  rw [numeric_coreached_inventory_convolution_arithmetic]
  unfold coreachedInventoryConvolutionCell
  calc
    _ = arithmeticProfileInventorySum (numericCycleProfileWeight selected) (fun left =>
      arithmeticProfileInventorySum (numericCycleProfileWeight remainder) (fun right =>
        (numericEquivariantCoReachSinkTable pools selected left.multiplicity : Int) *
          (numericEquivariantReachableTable (numericCycleProfileSum pools selected) remainder right.multiplicity : Int) *
            numericCoReachedInventoryCoefficient selected remainder output.multiplicity left.multiplicity right.multiplicity)) := by
      apply arithmetic_profile_inventory_sum_congr
      intro left _
      apply arithmetic_profile_inventory_sum_congr
      intro right _
      rw [coreached_inventory_coefficient_cell_model selected]
    _ = _ := arithmetic_profile_inventory_pair_sum_model
      (numericCycleProfileWeight selected) (numericCycleProfileWeight remainder)
      (fun left right => (numericEquivariantCoReachSinkTable pools selected left : Int) *
        (numericEquivariantReachableTable (numericCycleProfileSum pools selected) remainder right : Int) *
          numericCoReachedInventoryCoefficient selected remainder output.multiplicity left right)

def guardedCoreachedInventoryConvolutionCell
    (coreached reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools selected remainder output : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    coreachedInventoryConvolutionCell coreached reachable pools selected remainder output

theorem guarded_coreached_inventory_convolution_cell_model (pools selected remainder output : NumericCycleProfile) :
    guardedCoreachedInventoryConvolutionCell
      (fun pool profile inventory => numericEquivariantCoReachSinkTable pool profile inventory.multiplicity)
      (fun pool profile inventory => numericEquivariantReachableTable pool profile inventory.multiplicity)
      pools selected remainder output = numericCoReachedInventoryConvolution pools selected remainder output.multiplicity := by
  unfold guardedCoreachedInventoryConvolutionCell
  by_cases empty : numericCycleProfileWeight remainder = 0
  · rw [ite_eq_left empty, numeric_coreached_convolution_full_selected pools selected remainder empty]
  · rw [ite_eq_right empty]
    exact coreached_inventory_convolution_cell_model pools selected remainder output

theorem guarded_coreached_inventory_convolution_smaller_lookup (parentWeight : Nat)
    (pools selected remainder output : NumericCycleProfile)
    (split : numericCycleProfileWeight selected + numericCycleProfileWeight remainder = parentWeight)
    (firstCoreached secondCoreached firstReachable secondReachable :
      NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (coreached : ∀ child, numericCycleProfileWeight child < parentWeight → ∀ inventory,
      firstCoreached pools child inventory = secondCoreached pools child inventory)
    (reachable : ∀ pool child inventory, firstReachable pool child inventory = secondReachable pool child inventory) :
    guardedCoreachedInventoryConvolutionCell firstCoreached firstReachable pools selected remainder output =
      guardedCoreachedInventoryConvolutionCell secondCoreached secondReachable pools selected remainder output := by
  unfold guardedCoreachedInventoryConvolutionCell
  by_cases empty : numericCycleProfileWeight remainder = 0
  · rw [ite_eq_left empty, ite_eq_left empty]
  · rw [ite_eq_right empty, ite_eq_right empty]
    unfold coreachedInventoryConvolutionCell
    apply arithmetic_profile_inventory_sum_congr
    intro left _
    apply arithmetic_profile_inventory_sum_congr
    intro right _
    rw [coreached selected (by omega) left, reachable]

end ReducibleFlow.Formal

