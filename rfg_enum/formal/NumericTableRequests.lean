module
public import NumericFixedHeaderProfileTransition

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

inductive NumericTableRequest where
  | block (profile output : NumericCycleProfile)
  | acyclic (profile output : NumericCycleProfile)
  | reachable (pools profile output : NumericCycleProfile)
  | markedAcyclic (unmarked marked output : NumericCycleProfile)
  | markedReachable (unmarked marked output : NumericCycleProfile)
  | fixedHeader (profile : NumericCycleProfile)

def numericTableRequestWeight : NumericTableRequest → Nat
  | .block profile _ => numericCycleProfileWeight profile
  | .acyclic profile _ => numericCycleProfileWeight profile
  | .reachable _ profile _ => numericCycleProfileWeight profile
  | .markedAcyclic unmarked marked _ => numericCycleProfileWeight unmarked + numericCycleProfileWeight marked
  | .markedReachable unmarked marked _ => numericCycleProfileWeight unmarked + numericCycleProfileWeight marked
  | .fixedHeader profile => numericCycleProfileWeight profile

def numericTableRequestStage : NumericTableRequest → Nat
  | .block _ _ => 0
  | .acyclic _ _ => 1
  | .reachable _ _ _ => 2
  | .markedAcyclic _ _ _ => 3
  | .markedReachable _ _ _ => 4
  | .fixedHeader _ => 5

def numericTableRequestRank (request : NumericTableRequest) : Nat :=
  numericTableRequestWeight request * 6 + numericTableRequestStage request

noncomputable def numericTableRequestSemantic : NumericTableRequest → Int
  | .block profile output => numericEquivariantBlockTable profile output.multiplicity
  | .acyclic profile output => numericEquivariantAcyclicTable profile output.multiplicity
  | .reachable pools profile output => numericEquivariantReachableTable pools profile output.multiplicity
  | .markedAcyclic unmarked marked output => numericEquivariantMarkedAcyclicTable unmarked marked output.multiplicity
  | .markedReachable unmarked marked output => numericEquivariantMarkedReachableTable unmarked marked output.multiplicity
  | .fixedHeader profile => numericFixedHeaderTable profile

theorem numeric_table_request_stage_lt (request : NumericTableRequest) : numericTableRequestStage request < 6 := by
  cases request <;> simp [numericTableRequestStage]

theorem numeric_table_request_rank_smaller_weight (child parent : NumericTableRequest)
    (smaller : numericTableRequestWeight child < numericTableRequestWeight parent) :
    numericTableRequestRank child < numericTableRequestRank parent := by
  have stageBound := numeric_table_request_stage_lt child
  unfold numericTableRequestRank
  omega

theorem numeric_table_request_rank_earlier_stage (child parent : NumericTableRequest)
    (bounded : numericTableRequestWeight child ≤ numericTableRequestWeight parent)
    (earlier : numericTableRequestStage child < numericTableRequestStage parent) :
    numericTableRequestRank child < numericTableRequestRank parent := by
  unfold numericTableRequestRank
  omega

end ReducibleFlow.Formal

