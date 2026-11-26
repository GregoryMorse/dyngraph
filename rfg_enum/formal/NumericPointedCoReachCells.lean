module
public import NumericCoReachSinkCells
public import RootedExitArithmeticFixedFormula

@[expose] public section

/-! Executable pointed co-reaching convolution. The selected tail omits
the distinguished exit; its full inventory and feeder pool retain that exit. -/
namespace ReducibleFlow.Formal

theorem numeric_pointed_coreach_table_outside_support (pools unmarked : NumericCycleProfile)
    (inventory : Nat → Nat) (outside : inventory ∉ numericInventorySupport (numericRootPoolProfile unmarked)) :
    numericPointedCoReachTable pools unmarked inventory = 0 := by
  let vertices := optionListing (numericCycleProfileVertexListing unmarked)
  let permutation := protectedOptionLabels (numericCycleProfilePermutation unmarked)
  have removed := (protected_option_complement_profile (numericCycleProfileVertexListing unmarked)
    (numericCycleProfilePermutation unmarked)).trans (numeric_cycle_profile_permutation_inventory unmarked)
  have same : PermutationOrbitInventory vertices permutation = (numericRootPoolProfile unmarked).multiplicity :=
    (fixed_exit_full_numeric_profile vertices permutation none rfl).trans
      (congrArg (fun multiplicity => addOrbitInventories numericFixedRootProfile.multiplicity multiplicity) removed)
  have counted := equivariant_pointed_inventory_full_proper_count (numericCycleProfileVertexListing pools)
    (numericCycleProfilePermutation pools) vertices permutation none rfl inventory
  rw [numeric_equivariant_reachable_table_model _ _ pools (numeric_cycle_profile_permutation_inventory pools)
    vertices permutation (numericRootPoolProfile unmarked) same,
    numeric_equivariant_reachable_table_outside_support pools (numericRootPoolProfile unmarked) inventory outside] at counted
  change 0 = numericPointedCoReachTable pools unmarked inventory + _ at counted
  omega

theorem numeric_pointed_coreached_convolution_full_selected (pools selected remainder : NumericCycleProfile)
    (zero : numericCycleProfileWeight remainder = 0) (inventory : Nat → Nat) :
    numericPointedCoReachedInventoryConvolution pools selected remainder inventory = 0 := by
  unfold numericPointedCoReachedInventoryConvolution
  apply numeric_inventory_sum_zero_weights selected
  intro left
  apply numeric_inventory_sum_zero_weights remainder
  intro right
  unfold numericPointedCoReachedInventoryCoefficient
  rw [ite_eq_left zero, Int.mul_zero]

theorem numeric_pointed_coreached_inventory_convolution_arithmetic (pools selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) :
    numericPointedCoReachedInventoryConvolution pools (numericRootPoolProfile selected) remainder inventory =
      arithmeticInventorySum (numericCycleProfileWeight (numericRootPoolProfile selected)) (fun left =>
        arithmeticInventorySum (numericCycleProfileWeight remainder) (fun right =>
          (numericPointedCoReachTable pools selected left : Int) *
            (numericEquivariantReachableTable (numericCycleProfileSum pools (numericRootPoolProfile selected)) remainder right : Int) *
              numericPointedCoReachedInventoryCoefficient (numericRootPoolProfile selected) remainder inventory left right)) := by
  unfold numericPointedCoReachedInventoryConvolution
  have values : numericPointedCoReachTable pools (numericCycleProfileRemoveUnit (numericRootPoolProfile selected)) =
      numericPointedCoReachTable pools selected := by
    funext inventory
    rw [numeric_pointed_coreach_table_profile_invariant _ _ _ _ rfl (numeric_root_pool_remove_unit_profile selected)]
  rw [values]
  apply numeric_inventory_pair_sum_arithmetic
  · intro left right outside
    rw [numeric_pointed_coreach_table_outside_support pools selected left outside,
      Int.natCast_zero, Int.zero_mul, Int.zero_mul]
  · intro left right outside
    rw [numeric_equivariant_reachable_table_outside_support
      (numericCycleProfileSum pools (numericRootPoolProfile selected)) remainder right outside,
      Int.natCast_zero, Int.mul_zero, Int.zero_mul]

def pointedCoreachedInventoryConvolutionCell
    (coreached reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools selected remainder output : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight (numericRootPoolProfile selected)) (fun left =>
    arithmeticProfileInventorySum (numericCycleProfileWeight remainder) (fun right =>
      (coreached pools selected left : Int) *
        (reachable (numericCycleProfileSum pools (numericRootPoolProfile selected)) remainder right : Int) *
          coreachedInventoryCoefficientCell remainder output left right))

theorem pointed_coreached_inventory_convolution_cell_model (pools selected remainder output : NumericCycleProfile) :
    pointedCoreachedInventoryConvolutionCell
      (fun pool profile inventory => numericPointedCoReachTable pool profile inventory.multiplicity)
      (fun pool profile inventory => numericEquivariantReachableTable pool profile inventory.multiplicity)
      pools selected remainder output =
        numericPointedCoReachedInventoryConvolution pools (numericRootPoolProfile selected) remainder output.multiplicity := by
  rw [numeric_pointed_coreached_inventory_convolution_arithmetic]
  unfold pointedCoreachedInventoryConvolutionCell
  calc
    _ = arithmeticProfileInventorySum (numericCycleProfileWeight (numericRootPoolProfile selected)) (fun left =>
      arithmeticProfileInventorySum (numericCycleProfileWeight remainder) (fun right =>
        (numericPointedCoReachTable pools selected left.multiplicity : Int) *
          (numericEquivariantReachableTable (numericCycleProfileSum pools (numericRootPoolProfile selected)) remainder right.multiplicity : Int) *
            numericPointedCoReachedInventoryCoefficient (numericRootPoolProfile selected) remainder output.multiplicity
              left.multiplicity right.multiplicity)) := by
      apply arithmetic_profile_inventory_sum_congr
      intro left _
      apply arithmetic_profile_inventory_sum_congr
      intro right _
      rw [coreached_inventory_coefficient_cell_model (numericRootPoolProfile selected)]
      rfl
    _ = _ := arithmetic_profile_inventory_pair_sum_model
      (numericCycleProfileWeight (numericRootPoolProfile selected)) (numericCycleProfileWeight remainder)
      (fun left right => (numericPointedCoReachTable pools selected left : Int) *
        (numericEquivariantReachableTable (numericCycleProfileSum pools (numericRootPoolProfile selected)) remainder right : Int) *
          numericPointedCoReachedInventoryCoefficient (numericRootPoolProfile selected) remainder output.multiplicity left right)

def guardedPointedCoreachedInventoryConvolutionCell
    (coreached reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools selected remainder output : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    pointedCoreachedInventoryConvolutionCell coreached reachable pools selected remainder output

theorem guarded_pointed_coreached_inventory_convolution_cell_model (pools selected remainder output : NumericCycleProfile) :
    guardedPointedCoreachedInventoryConvolutionCell
      (fun pool profile inventory => numericPointedCoReachTable pool profile inventory.multiplicity)
      (fun pool profile inventory => numericEquivariantReachableTable pool profile inventory.multiplicity)
      pools selected remainder output =
        numericPointedCoReachedInventoryConvolution pools (numericRootPoolProfile selected) remainder output.multiplicity := by
  unfold guardedPointedCoreachedInventoryConvolutionCell
  by_cases empty : numericCycleProfileWeight remainder = 0
  · rw [ite_eq_left empty, numeric_pointed_coreached_convolution_full_selected pools _ remainder empty]
  · rw [ite_eq_right empty]
    exact pointed_coreached_inventory_convolution_cell_model pools selected remainder output

theorem guarded_pointed_coreached_inventory_convolution_smaller_lookup (parentWeight : Nat)
    (pools selected remainder output : NumericCycleProfile)
    (split : numericCycleProfileWeight selected + numericCycleProfileWeight remainder = parentWeight)
    (firstCoreached secondCoreached firstReachable secondReachable :
      NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (coreached : ∀ child, numericCycleProfileWeight child < parentWeight → ∀ inventory,
      firstCoreached pools child inventory = secondCoreached pools child inventory)
    (reachable : ∀ pool child inventory, firstReachable pool child inventory = secondReachable pool child inventory) :
    guardedPointedCoreachedInventoryConvolutionCell firstCoreached firstReachable pools selected remainder output =
      guardedPointedCoreachedInventoryConvolutionCell secondCoreached secondReachable pools selected remainder output := by
  unfold guardedPointedCoreachedInventoryConvolutionCell
  by_cases empty : numericCycleProfileWeight remainder = 0
  · rw [ite_eq_left empty, ite_eq_left empty]
  · rw [ite_eq_right empty, ite_eq_right empty]
    unfold pointedCoreachedInventoryConvolutionCell
    apply arithmetic_profile_inventory_sum_congr
    intro left _
    apply arithmetic_profile_inventory_sum_congr
    intro right _
    rw [coreached selected (by omega) left, reachable]

end ReducibleFlow.Formal

