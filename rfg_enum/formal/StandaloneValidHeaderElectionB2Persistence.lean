module
public import StandaloneValidHeaderElectionB2Evaluator

@[expose] public section

/-! Actual B2 initial dictionary and unbounded own-cache behaviour:
seed(0,0,0)=1, all keys retained, exact hits/parent/repeat/signed zeros. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderElectionB2Initial : StandaloneValidHeaderElectionB2Memo := [((0, 0, 0), 1)]

theorem standalone_valid_header_election_b2_initial_models (ordinary correction : Nat → Int) :
    StandaloneValidHeaderElectionB2Models ordinary correction standaloneValidHeaderElectionB2Initial := by
  have correct : (1 : Int) = standaloneValidHeaderElectionB2Value ordinary correction (0, 0, 0) := by
    rw [standaloneValidHeaderElectionB2Value, signed_colored_partition_number_zero, ite_eq_left ⟨rfl, rfl⟩]
  exact standalone_valid_header_scalar_store_models _ [] (standalone_valid_header_scalar_empty_models _) (0, 0, 0) 1 correct

theorem standalone_valid_header_election_b2_fuel_retains (ordinary correction : Nat → Int) (fuel : Nat)
    (key : StandaloneValidHeaderElectionB2Key) (memo : StandaloneValidHeaderElectionB2Memo) :
    StandaloneValidHeaderScalarRetains memo (standaloneValidHeaderElectionB2Fuel ordinary correction fuel key memo).snd := by
  induction fuel generalizing key memo with
  | zero => exact standalone_valid_header_scalar_retains_refl memo
  | succ fuel ih =>
    cases found : memo.lookup key with
    | some value =>
      rw [standaloneValidHeaderElectionB2Fuel, found]
      exact standalone_valid_header_scalar_retains_refl memo
    | none =>
      rw [standaloneValidHeaderElectionB2Fuel, found]
      by_cases empty : key.snd.fst + key.snd.snd = 0
      · rw [ite_eq_left empty]
        exact fun target member => standalone_valid_header_scalar_store_keeps_key memo key target _ member
      · rw [ite_eq_right empty]
        by_cases zero : key.fst = 0
        · rw [ite_eq_left zero]
          exact fun target member => standalone_valid_header_scalar_store_keeps_key memo key target 0 member
        · rw [ite_eq_right zero]
          have terms := standalone_valid_header_scalar_terms_preserves
            (standaloneValidHeaderElectionB2Row ordinary correction (standaloneValidHeaderElectionB2Fuel ordinary correction fuel) key)
            (fun _ value => value) (List.range' 1 key.fst) StandaloneValidHeaderScalarRetains
            standalone_valid_header_scalar_retains_refl standalone_valid_header_scalar_retains_trans
            (fun m _ state => standalone_valid_header_election_b2_row_retains ordinary correction _ key m ih state) memo
          exact fun target member => standalone_valid_header_scalar_store_keeps_key _ key target _ (terms target member)

theorem standalone_valid_header_election_b2_query_retains (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (memo : StandaloneValidHeaderElectionB2Memo) :
    StandaloneValidHeaderScalarRetains memo (standaloneValidHeaderElectionB2Query ordinary correction key memo).snd :=
  standalone_valid_header_election_b2_fuel_retains ordinary correction _ key memo

theorem standalone_valid_header_election_b2_query_hit (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (memo : StandaloneValidHeaderElectionB2Memo)
    (value : Int) (found : memo.lookup key = some value) :
    standaloneValidHeaderElectionB2Query ordinary correction key memo = (value, memo) := by
  rw [standalone_valid_header_election_b2_source_equation, found]

theorem standalone_valid_header_election_b2_query_parent (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (memo : StandaloneValidHeaderElectionB2Memo) :
    (standaloneValidHeaderElectionB2Query ordinary correction key memo).snd.lookup key =
      some (standaloneValidHeaderElectionB2Query ordinary correction key memo).fst := by
  rw [standalone_valid_header_election_b2_source_equation]
  cases found : memo.lookup key with
  | some value => exact found
  | none =>
    by_cases empty : key.snd.fst + key.snd.snd = 0
    · rw [ite_eq_left empty]; exact standalone_valid_header_scalar_store_getter _ _ _
    · rw [ite_eq_right empty]
      by_cases zero : key.fst = 0
      · rw [ite_eq_left zero]; exact standalone_valid_header_scalar_store_getter _ _ _
      · rw [ite_eq_right zero]; exact standalone_valid_header_scalar_store_getter _ _ _

theorem standalone_valid_header_election_b2_query_repeat (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (memo : StandaloneValidHeaderElectionB2Memo) :
    standaloneValidHeaderElectionB2Query ordinary correction key (standaloneValidHeaderElectionB2Query ordinary correction key memo).snd =
      standaloneValidHeaderElectionB2Query ordinary correction key memo := by
  rw [standalone_valid_header_election_b2_query_hit ordinary correction key _ _
    (standalone_valid_header_election_b2_query_parent ordinary correction key memo)]

theorem standalone_valid_header_election_b2_seed_hit (ordinary correction : Nat → Int) :
    standaloneValidHeaderElectionB2Query ordinary correction (0, 0, 0) standaloneValidHeaderElectionB2Initial =
      (1, standaloneValidHeaderElectionB2Initial) := by
  apply standalone_valid_header_election_b2_query_hit
  rfl

end ReducibleFlow.Formal

