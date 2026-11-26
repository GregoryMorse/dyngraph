module
public import NumericPointedCoReachCells
public import NumericTableEvaluatorModels

@[expose] public section

/-! Genuine G3 evaluation: only unmarked cycles are selected recursively.
The real exit remains in every selected co-reaching part and feeding pool. -/
namespace ReducibleFlow.Formal

def pointedCoreachProfileTransitionCell
    (coreached reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools unmarked output : NumericCycleProfile) : Nat :=
  Int.toNat ((reachable pools (numericRootPoolProfile unmarked) output : Int) -
    ((numericCycleVectorArithmeticListing unmarked).elements.map (fun vector =>
      numericCycleSelectionBinomial unmarked vector * guardedPointedCoreachedInventoryConvolutionCell coreached reachable
        pools (numericCycleSelectedProfile unmarked vector) (numericCycleRemainderProfile unmarked vector) output)).sum)

theorem pointed_coreach_profile_transition_cell_model (pools unmarked output : NumericCycleProfile) :
    pointedCoreachProfileTransitionCell
      (fun pool profile inventory => numericPointedCoReachTable pool profile inventory.multiplicity)
      (fun pool profile inventory => numericEquivariantReachableTable pool profile inventory.multiplicity)
      pools unmarked output = numericPointedCoReachTable pools unmarked output.multiplicity := by
  unfold pointedCoreachProfileTransitionCell
  have residual :
      ((numericCycleVectorArithmeticListing unmarked).elements.map (fun vector =>
        numericCycleSelectionBinomial unmarked vector * guardedPointedCoreachedInventoryConvolutionCell
          (fun pool profile inventory => numericPointedCoReachTable pool profile inventory.multiplicity)
          (fun pool profile inventory => numericEquivariantReachableTable pool profile inventory.multiplicity)
          pools (numericCycleSelectedProfile unmarked vector) (numericCycleRemainderProfile unmarked vector) output)).sum =
      ((numericCycleVectorArithmeticListing unmarked).elements.map (fun vector =>
        numericCycleSelectionBinomial unmarked vector * numericPointedCoReachedInventoryConvolution pools
          (numericRootPoolProfile (numericCycleSelectedProfile unmarked vector))
          (numericCycleRemainderProfile unmarked vector) output.multiplicity)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro vector _
    rw [guarded_pointed_coreached_inventory_convolution_cell_model]
  rw [residual]
  have counted := numeric_pointed_coreach_arithmetic_vector_recurrence pools unmarked output.multiplicity
  rw [numeric_cycle_vector_arithmetic_integer_sum] at counted
  exact (congrArg Int.toNat counted).symm

theorem pointed_coreach_profile_transition_smaller_lookup (pools unmarked output : NumericCycleProfile)
    (firstCoreached secondCoreached firstReachable secondReachable :
      NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (coreached : ∀ child, numericCycleProfileWeight child < numericCycleProfileWeight unmarked → ∀ inventory,
      firstCoreached pools child inventory = secondCoreached pools child inventory)
    (reachable : ∀ pool child inventory, firstReachable pool child inventory = secondReachable pool child inventory) :
    pointedCoreachProfileTransitionCell firstCoreached firstReachable pools unmarked output =
      pointedCoreachProfileTransitionCell secondCoreached secondReachable pools unmarked output := by
  unfold pointedCoreachProfileTransitionCell
  rw [reachable pools (numericRootPoolProfile unmarked) output]
  apply congrArg Int.toNat
  apply congrArg (fun residual : Int => (secondReachable pools (numericRootPoolProfile unmarked) output : Int) - residual)
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  rw [guarded_pointed_coreached_inventory_convolution_smaller_lookup (numericCycleProfileWeight unmarked)
    pools (numericCycleSelectedProfile unmarked vector) (numericCycleRemainderProfile unmarked vector) output
    (numeric_selection_profile_weight_split unmarked vector) firstCoreached secondCoreached firstReachable secondReachable
    coreached reachable]

def numericPointedCoReachEvaluateFuel : Nat → NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat
  | 0, _, _, _ => 0
  | fuel + 1, pools, unmarked, output =>
      pointedCoreachProfileTransitionCell (numericPointedCoReachEvaluateFuel fuel) numericReachableEvaluate pools unmarked output

theorem numeric_pointed_coreach_evaluate_fuel_correct (fuel : Nat) (pools unmarked output : NumericCycleProfile)
    (enough : numericCycleProfileWeight unmarked < fuel) :
    numericPointedCoReachEvaluateFuel fuel pools unmarked output = numericPointedCoReachTable pools unmarked output.multiplicity := by
  induction fuel generalizing pools unmarked output with
  | zero => omega
  | succ fuel ih =>
    change pointedCoreachProfileTransitionCell (numericPointedCoReachEvaluateFuel fuel) numericReachableEvaluate pools unmarked output = _
    exact (pointed_coreach_profile_transition_smaller_lookup pools unmarked output
      (numericPointedCoReachEvaluateFuel fuel)
      (fun pool profile inventory => numericPointedCoReachTable pool profile inventory.multiplicity)
      numericReachableEvaluate (fun pool profile inventory => numericEquivariantReachableTable pool profile inventory.multiplicity)
      (fun child smaller inventory => ih pools child inventory (by omega)) numeric_reachable_evaluate_model).trans
        (pointed_coreach_profile_transition_cell_model pools unmarked output)

def numericPointedCoReachEvaluate (pools unmarked output : NumericCycleProfile) : Nat :=
  numericPointedCoReachEvaluateFuel (numericCycleProfileWeight unmarked + 1) pools unmarked output

theorem numeric_pointed_coreach_evaluate_model (pools unmarked output : NumericCycleProfile) :
    numericPointedCoReachEvaluate pools unmarked output = numericPointedCoReachTable pools unmarked output.multiplicity :=
  numeric_pointed_coreach_evaluate_fuel_correct _ pools unmarked output (Nat.lt_succ_self _)

theorem numeric_pointed_coreach_evaluate_outside_support (pools unmarked output : NumericCycleProfile)
    (outside : output.multiplicity ∉ numericInventorySupport (numericRootPoolProfile unmarked)) :
    numericPointedCoReachEvaluate pools unmarked output = 0 := by
  rw [numeric_pointed_coreach_evaluate_model, numeric_pointed_coreach_table_outside_support pools unmarked output.multiplicity outside]

end ReducibleFlow.Formal

