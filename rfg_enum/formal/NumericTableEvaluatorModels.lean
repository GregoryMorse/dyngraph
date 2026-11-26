module
public import NumericTableEvaluator

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReducibleFlow.Formal

def numericBlockEvaluate (profile output : NumericCycleProfile) : Nat :=
  (numericTableEvaluate (.block profile output)).toNat

def numericAcyclicEvaluate (profile output : NumericCycleProfile) : Nat :=
  (numericTableEvaluate (.acyclic profile output)).toNat

def numericReachableEvaluate (pools profile output : NumericCycleProfile) : Nat :=
  (numericTableEvaluate (.reachable pools profile output)).toNat

def numericMarkedAcyclicEvaluate (unmarked marked output : NumericCycleProfile) : Int :=
  numericTableEvaluate (.markedAcyclic unmarked marked output)

def numericMarkedReachableEvaluate (unmarked marked output : NumericCycleProfile) : Int :=
  numericTableEvaluate (.markedReachable unmarked marked output)

def numericFixedHeaderEvaluate (profile : NumericCycleProfile) : Nat :=
  (numericTableEvaluate (.fixedHeader profile)).toNat

theorem numeric_block_evaluate_model (profile output : NumericCycleProfile) :
    numericBlockEvaluate profile output = numericEquivariantBlockTable profile output.multiplicity :=
  congrArg Int.toNat (numeric_table_evaluate_correct (.block profile output))

theorem numeric_acyclic_evaluate_model (profile output : NumericCycleProfile) :
    numericAcyclicEvaluate profile output = numericEquivariantAcyclicTable profile output.multiplicity :=
  congrArg Int.toNat (numeric_table_evaluate_correct (.acyclic profile output))

theorem numeric_reachable_evaluate_model (pools profile output : NumericCycleProfile) :
    numericReachableEvaluate pools profile output = numericEquivariantReachableTable pools profile output.multiplicity :=
  congrArg Int.toNat (numeric_table_evaluate_correct (.reachable pools profile output))

theorem numeric_marked_acyclic_evaluate_model (unmarked marked output : NumericCycleProfile) :
    numericMarkedAcyclicEvaluate unmarked marked output = numericEquivariantMarkedAcyclicTable unmarked marked output.multiplicity :=
  numeric_table_evaluate_correct (.markedAcyclic unmarked marked output)

theorem numeric_marked_reachable_evaluate_model (unmarked marked output : NumericCycleProfile) :
    numericMarkedReachableEvaluate unmarked marked output = numericEquivariantMarkedReachableTable unmarked marked output.multiplicity :=
  numeric_table_evaluate_correct (.markedReachable unmarked marked output)

theorem numeric_fixed_header_evaluate_model (profile : NumericCycleProfile) :
    numericFixedHeaderEvaluate profile = numericFixedHeaderTable profile :=
  congrArg Int.toNat (numeric_table_evaluate_correct (.fixedHeader profile))

def numericMarkedReturnCoreEvaluate (unmarked marked : NumericCycleProfile) : Int :=
  markedReturnCoreProfileCell numericMarkedReachableEvaluate unmarked marked

theorem numeric_marked_return_core_evaluate_model (unmarked marked : NumericCycleProfile) :
    numericMarkedReturnCoreEvaluate unmarked marked = numericMarkedReturnCoreTable unmarked marked := by
  unfold numericMarkedReturnCoreEvaluate
  have same : numericMarkedReachableEvaluate =
      (fun childUnmarked childMarked inventory => numericEquivariantMarkedReachableTable childUnmarked childMarked inventory.multiplicity) := by
    funext childUnmarked childMarked inventory
    exact numeric_marked_reachable_evaluate_model childUnmarked childMarked inventory
  rw [same]
  exact marked_return_core_profile_cell_model unmarked marked

end ReducibleFlow.Formal

