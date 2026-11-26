module
public import NumericCoReachSinkCells
public import NumericTableEvaluatorModels

@[expose] public section

/-! A genuine terminating E/G2 evaluator. The growing feeder pool does
not enter the descent measure: every effective E call has fewer vertices. -/
namespace ReducibleFlow.Formal

def coreachSinkProfileTransitionCell
    (coreached reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools profile output : NumericCycleProfile) : Nat :=
  Int.toNat ((2 ^ numericCycleProfileCycleCount profile : Nat) * (reachable pools profile output : Int) -
    ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
      numericCycleSelectionBinomial profile vector * guardedCoreachedInventoryConvolutionCell coreached reachable
        pools (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) output)).sum)

theorem coreach_sink_profile_transition_cell_model (pools profile output : NumericCycleProfile) :
    coreachSinkProfileTransitionCell
      (fun pool child inventory => numericEquivariantCoReachSinkTable pool child inventory.multiplicity)
      (fun pool child inventory => numericEquivariantReachableTable pool child inventory.multiplicity)
      pools profile output = numericEquivariantCoReachSinkTable pools profile output.multiplicity := by
  unfold coreachSinkProfileTransitionCell
  have residual :
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        numericCycleSelectionBinomial profile vector * guardedCoreachedInventoryConvolutionCell
          (fun pool child inventory => numericEquivariantCoReachSinkTable pool child inventory.multiplicity)
          (fun pool child inventory => numericEquivariantReachableTable pool child inventory.multiplicity)
          pools (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) output)).sum =
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        numericCycleSelectionBinomial profile vector * numericCoReachedInventoryConvolution pools
          (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) output.multiplicity)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro vector _
    rw [guarded_coreached_inventory_convolution_cell_model]
  rw [residual]
  exact (congrArg Int.toNat (numeric_coreach_sink_arithmetic_vector_recurrence pools profile output.multiplicity)).symm

theorem coreach_sink_profile_transition_smaller_lookup (pools profile output : NumericCycleProfile)
    (firstCoreached secondCoreached firstReachable secondReachable :
      NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (coreached : ∀ child, numericCycleProfileWeight child < numericCycleProfileWeight profile → ∀ inventory,
      firstCoreached pools child inventory = secondCoreached pools child inventory)
    (reachable : ∀ pool child inventory, firstReachable pool child inventory = secondReachable pool child inventory) :
    coreachSinkProfileTransitionCell firstCoreached firstReachable pools profile output =
      coreachSinkProfileTransitionCell secondCoreached secondReachable pools profile output := by
  unfold coreachSinkProfileTransitionCell
  rw [reachable pools profile output]
  apply congrArg Int.toNat
  apply congrArg (fun residual : Int =>
    (2 ^ numericCycleProfileCycleCount profile : Nat) * (secondReachable pools profile output : Int) - residual)
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  rw [guarded_coreached_inventory_convolution_smaller_lookup (numericCycleProfileWeight profile)
    pools (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) output
    (numeric_selection_profile_weight_split profile vector) firstCoreached secondCoreached firstReachable secondReachable
    coreached reachable]

def numericCoReachSinkEvaluateFuel : Nat → NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat
  | 0, _, _, _ => 0
  | fuel + 1, pools, profile, output =>
      coreachSinkProfileTransitionCell (numericCoReachSinkEvaluateFuel fuel) numericReachableEvaluate pools profile output

theorem numeric_coreach_sink_evaluate_fuel_correct (fuel : Nat) (pools profile output : NumericCycleProfile)
    (enough : numericCycleProfileWeight profile < fuel) :
    numericCoReachSinkEvaluateFuel fuel pools profile output = numericEquivariantCoReachSinkTable pools profile output.multiplicity := by
  induction fuel generalizing pools profile output with
  | zero => omega
  | succ fuel ih =>
    change coreachSinkProfileTransitionCell (numericCoReachSinkEvaluateFuel fuel) numericReachableEvaluate pools profile output = _
    exact (coreach_sink_profile_transition_smaller_lookup pools profile output
      (numericCoReachSinkEvaluateFuel fuel)
      (fun pool child inventory => numericEquivariantCoReachSinkTable pool child inventory.multiplicity)
      numericReachableEvaluate (fun pool child inventory => numericEquivariantReachableTable pool child inventory.multiplicity)
      (fun child smaller inventory => ih pools child inventory (by omega)) numeric_reachable_evaluate_model).trans
        (coreach_sink_profile_transition_cell_model pools profile output)

def numericCoReachSinkEvaluate (pools profile output : NumericCycleProfile) : Nat :=
  numericCoReachSinkEvaluateFuel (numericCycleProfileWeight profile + 1) pools profile output

theorem numeric_coreach_sink_evaluate_model (pools profile output : NumericCycleProfile) :
    numericCoReachSinkEvaluate pools profile output = numericEquivariantCoReachSinkTable pools profile output.multiplicity :=
  numeric_coreach_sink_evaluate_fuel_correct _ pools profile output (Nat.lt_succ_self _)

theorem numeric_coreach_sink_evaluate_outside_support (pools profile output : NumericCycleProfile)
    (outside : output.multiplicity ∉ numericInventorySupport profile) : numericCoReachSinkEvaluate pools profile output = 0 := by
  rw [numeric_coreach_sink_evaluate_model, numeric_equivariant_coreach_sink_table_outside_support pools profile output.multiplicity outside]

end ReducibleFlow.Formal

