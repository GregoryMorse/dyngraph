module
public import NumericTableRequests

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReducibleFlow.Formal

def numericTableStep (lookup : NumericTableRequest → Int) : NumericTableRequest → Int
  | .block profile output =>
    blockProfileTransitionCell (fun child => (lookup (.fixedHeader child)).toNat)
      (fun child inventory => (lookup (.block child inventory)).toNat) profile output
  | .acyclic profile output =>
    acyclicProfileTransitionCell (fun child inventory => (lookup (.block child inventory)).toNat)
      (fun child inventory => (lookup (.acyclic child inventory)).toNat) profile output
  | .reachable pools profile output =>
    reachableProfileTransitionCell (fun child inventory => (lookup (.acyclic child inventory)).toNat)
      (fun pool child inventory => (lookup (.reachable pool child inventory)).toNat) pools profile output
  | .markedAcyclic unmarked marked output =>
    markedAcyclicProfileTransitionCell (fun child inventory => (lookup (.block child inventory)).toNat)
      (fun child inventory => (lookup (.acyclic child inventory)).toNat) unmarked marked output
  | .markedReachable unmarked marked output =>
    markedReachableProfileTransitionCell
      (fun childUnmarked childMarked inventory => lookup (.markedAcyclic childUnmarked childMarked inventory))
      (fun childUnmarked childMarked inventory => lookup (.markedReachable childUnmarked childMarked inventory))
      unmarked marked output
  | .fixedHeader profile =>
    fixedHeaderProfileTransitionCell
      (fun childUnmarked childMarked inventory => lookup (.markedReachable childUnmarked childMarked inventory)) profile

theorem numeric_table_step_semantic (request : NumericTableRequest) :
    numericTableStep numericTableRequestSemantic request = numericTableRequestSemantic request := by
  cases request with
  | block profile output =>
    simpa only [numericTableStep, numericTableRequestSemantic, Int.toNat_natCast] using
      congrArg (fun value : Nat => (value : Int)) (block_profile_transition_cell_model profile output)
  | acyclic profile output =>
    simpa only [numericTableStep, numericTableRequestSemantic, Int.toNat_natCast] using
      congrArg (fun value : Nat => (value : Int)) (acyclic_profile_transition_cell_model profile output)
  | reachable pools profile output =>
    simpa only [numericTableStep, numericTableRequestSemantic, Int.toNat_natCast] using
      congrArg (fun value : Nat => (value : Int)) (reachable_profile_transition_cell_model pools profile output)
  | markedAcyclic unmarked marked output =>
    simpa only [numericTableStep, numericTableRequestSemantic, Int.toNat_natCast] using
      marked_acyclic_profile_transition_cell_model unmarked marked output
  | markedReachable unmarked marked output =>
    simpa only [numericTableStep, numericTableRequestSemantic] using
      marked_reachable_profile_transition_cell_model unmarked marked output
  | fixedHeader profile =>
    simpa only [numericTableStep, numericTableRequestSemantic] using
      congrArg (fun value : Nat => (value : Int)) (fixed_header_profile_transition_cell_model profile)

end ReducibleFlow.Formal

