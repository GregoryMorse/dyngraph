module
public import NumericTableSteps

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReducibleFlow.Formal

theorem numeric_table_step_smaller_lookup (request : NumericTableRequest)
    (first second : NumericTableRequest → Int)
    (same : ∀ child, numericTableRequestRank child < numericTableRequestRank request → first child = second child) :
    numericTableStep first request = numericTableStep second request := by
  cases request with
  | block profile output =>
    apply congrArg (fun value : Nat => (value : Int))
    apply block_profile_transition_cell_smaller_lookup
    · intro child smaller
      apply congrArg Int.toNat
      exact same (.fixedHeader child)
        (numeric_table_request_rank_smaller_weight (.fixedHeader child) (.block profile output) smaller)
    · intro child smaller inventory
      apply congrArg Int.toNat
      exact same (.block child inventory)
        (numeric_table_request_rank_smaller_weight (.block child inventory) (.block profile output) smaller)
  | acyclic profile output =>
    apply congrArg (fun value : Nat => (value : Int))
    apply acyclic_profile_transition_cell_smaller_lookup
    · intro child bounded inventory
      apply congrArg Int.toNat
      exact same (.block child inventory)
        (numeric_table_request_rank_earlier_stage (.block child inventory) (.acyclic profile output) bounded (by simp [numericTableRequestStage]))
    · intro child smaller inventory
      apply congrArg Int.toNat
      exact same (.acyclic child inventory)
        (numeric_table_request_rank_smaller_weight (.acyclic child inventory) (.acyclic profile output) smaller)
  | reachable pools profile output =>
    apply congrArg (fun value : Nat => (value : Int))
    apply reachable_profile_transition_cell_smaller_lookup
    · intro child bounded inventory
      apply congrArg Int.toNat
      exact same (.acyclic child inventory)
        (numeric_table_request_rank_earlier_stage (.acyclic child inventory) (.reachable pools profile output) bounded (by simp [numericTableRequestStage]))
    · intro child smaller inventory
      apply congrArg Int.toNat
      exact same (.reachable pools child inventory)
        (numeric_table_request_rank_smaller_weight (.reachable pools child inventory) (.reachable pools profile output) smaller)
  | markedAcyclic unmarked marked output =>
    apply marked_acyclic_profile_transition_cell_bounded_lookup
    · intro child bounded inventory
      apply congrArg Int.toNat
      exact same (.block child inventory)
        (numeric_table_request_rank_earlier_stage (.block child inventory) (.markedAcyclic unmarked marked output) bounded (by simp [numericTableRequestStage]))
    · intro child bounded inventory
      apply congrArg Int.toNat
      exact same (.acyclic child inventory)
        (numeric_table_request_rank_earlier_stage (.acyclic child inventory) (.markedAcyclic unmarked marked output) bounded (by simp [numericTableRequestStage]))
  | markedReachable unmarked marked output =>
    unfold numericTableStep
    apply marked_reachable_profile_transition_cell_smaller_lookup unmarked marked output
      (fun childUnmarked childMarked inventory => first (.markedAcyclic childUnmarked childMarked inventory))
      (fun childUnmarked childMarked inventory => second (.markedAcyclic childUnmarked childMarked inventory))
      (fun childUnmarked childMarked inventory => first (.markedReachable childUnmarked childMarked inventory))
      (fun childUnmarked childMarked inventory => second (.markedReachable childUnmarked childMarked inventory))
    · intro childUnmarked childMarked bounded inventory
      exact same (.markedAcyclic childUnmarked childMarked inventory)
        (numeric_table_request_rank_earlier_stage (.markedAcyclic childUnmarked childMarked inventory)
          (.markedReachable unmarked marked output) bounded (by simp [numericTableRequestStage]))
    · intro childUnmarked childMarked smaller inventory
      exact same (.markedReachable childUnmarked childMarked inventory)
        (numeric_table_request_rank_smaller_weight (.markedReachable childUnmarked childMarked inventory)
          (.markedReachable unmarked marked output) smaller)
  | fixedHeader profile =>
    apply congrArg (fun value : Nat => (value : Int))
    apply fixed_header_profile_transition_cell_bounded_lookup
    intro unmarked marked bounded inventory
    exact same (.markedReachable unmarked marked inventory)
      (numeric_table_request_rank_earlier_stage (.markedReachable unmarked marked inventory)
        (.fixedHeader profile) bounded (by simp [numericTableRequestStage]))

end ReducibleFlow.Formal

