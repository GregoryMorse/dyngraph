module
public import NumericTableStepDependencies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def numericTableEvaluateFuel : Nat → NumericTableRequest → Int
  | 0, _ => 0
  | fuel + 1, request => numericTableStep (numericTableEvaluateFuel fuel) request

theorem numeric_table_evaluate_fuel_correct (fuel : Nat) (request : NumericTableRequest)
    (sufficient : numericTableRequestRank request < fuel) :
    numericTableEvaluateFuel fuel request = numericTableRequestSemantic request := by
  induction fuel generalizing request with
  | zero => omega
  | succ fuel ih =>
    change numericTableStep (numericTableEvaluateFuel fuel) request = numericTableRequestSemantic request
    exact (numeric_table_step_smaller_lookup request (numericTableEvaluateFuel fuel) numericTableRequestSemantic
      (fun child smaller => ih child (by omega))).trans (numeric_table_step_semantic request)

def numericTableEvaluate (request : NumericTableRequest) : Int :=
  numericTableEvaluateFuel (numericTableRequestRank request + 1) request

theorem numeric_table_evaluate_correct (request : NumericTableRequest) :
    numericTableEvaluate request = numericTableRequestSemantic request :=
  numeric_table_evaluate_fuel_correct (numericTableRequestRank request + 1) request (Nat.lt_succ_self _)

theorem numeric_table_evaluate_fuel_stable (request : NumericTableRequest) (firstFuel secondFuel : Nat)
    (firstEnough : numericTableRequestRank request < firstFuel)
    (secondEnough : numericTableRequestRank request < secondFuel) :
    numericTableEvaluateFuel firstFuel request = numericTableEvaluateFuel secondFuel request :=
  (numeric_table_evaluate_fuel_correct firstFuel request firstEnough).trans
    (numeric_table_evaluate_fuel_correct secondFuel request secondEnough).symm

theorem numeric_table_evaluate_fuel_fixpoint (lookup : NumericTableRequest → Int)
    (fixed : ∀ request, numericTableStep lookup request = lookup request)
    (fuel : Nat) (request : NumericTableRequest) (sufficient : numericTableRequestRank request < fuel) :
    numericTableEvaluateFuel fuel request = lookup request := by
  induction fuel generalizing request with
  | zero => omega
  | succ fuel ih =>
    change numericTableStep (numericTableEvaluateFuel fuel) request = lookup request
    exact (numeric_table_step_smaller_lookup request (numericTableEvaluateFuel fuel) lookup
      (fun child smaller => ih child (by omega))).trans (fixed request)

theorem numeric_table_fixpoint_unique (lookup : NumericTableRequest → Int)
    (fixed : ∀ request, numericTableStep lookup request = lookup request) :
    lookup = numericTableRequestSemantic := by
  funext request
  exact (numeric_table_evaluate_fuel_fixpoint lookup fixed
    (numericTableRequestRank request + 1) request (Nat.lt_succ_self _)).symm.trans
      (numeric_table_evaluate_correct request)

end ReducibleFlow.Formal

