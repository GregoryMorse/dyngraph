module
public import StandaloneValidHeaderElectionB2State

@[expose] public section

/-! Actual lexical B2 memo body for signed c/ch readers. OWN hit first;
zero colors BEFORE zero vertices; increasing m rows and actual two-child
cache threading. Counts come from the original colored-partition class. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderElectionB2Fuel (ordinary correction : Nat → Int) : Nat →
    StandaloneValidHeaderElectionB2Key → StandaloneValidHeaderElectionB2Memo → Int × StandaloneValidHeaderElectionB2Memo
  | 0, _, memo => (0, memo)
  | fuel + 1, key, memo =>
    match memo.lookup key with
    | some value => (value, memo)
    | none =>
      if key.snd.fst + key.snd.snd = 0 then
        let value := if key.fst = 0 then 1 else 0
        (value, standaloneValidHeaderScalarStore key value memo)
      else if key.fst = 0 then (0, standaloneValidHeaderScalarStore key 0 memo) else
        let terms := standaloneValidHeaderScalarTerms
          (standaloneValidHeaderElectionB2Row ordinary correction (standaloneValidHeaderElectionB2Fuel ordinary correction fuel) key)
          (fun _ value => value) (List.range' 1 key.fst) memo
        (terms.fst, standaloneValidHeaderScalarStore key terms.fst terms.snd)

theorem standalone_valid_header_election_b2_no_colors (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (empty : key.snd.fst + key.snd.snd = 0) :
    (if key.fst = 0 then (1 : Int) else 0) = standaloneValidHeaderElectionB2Value ordinary correction key := by
  have first : key.snd.fst = 0 := by omega
  have second : key.snd.snd = 0 := by omega
  unfold standaloneValidHeaderElectionB2Value
  rw [first, second]
  by_cases zero : key.fst = 0
  · rw [ite_eq_left zero, zero, signed_colored_partition_number_zero, ite_eq_left ⟨rfl, rfl⟩]
  · rw [ite_eq_right zero, signed_colored_partition_number_nonempty_no_blocks ordinary correction key.fst (by omega)]

theorem standalone_valid_header_election_b2_zero_vertices (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (zero : key.fst = 0) (colors : ¬ key.snd.fst + key.snd.snd = 0) :
    (0 : Int) = standaloneValidHeaderElectionB2Value ordinary correction key := by
  rw [standaloneValidHeaderElectionB2Value, zero, signed_colored_partition_number_zero,
    ite_eq_right (by omega)]

theorem standalone_valid_header_election_b2_fuel_models (ordinary correction : Nat → Int) (fuel : Nat)
    (key : StandaloneValidHeaderElectionB2Key) (enough : key.fst < fuel)
    (memo : StandaloneValidHeaderElectionB2Memo) (models : StandaloneValidHeaderElectionB2Models ordinary correction memo) :
    (standaloneValidHeaderElectionB2Fuel ordinary correction fuel key memo).fst = standaloneValidHeaderElectionB2Value ordinary correction key ∧
      StandaloneValidHeaderElectionB2Models ordinary correction (standaloneValidHeaderElectionB2Fuel ordinary correction fuel key memo).snd := by
  induction fuel generalizing key memo with
  | zero => omega
  | succ fuel ih =>
    cases found : memo.lookup key with
    | some value =>
      rw [standaloneValidHeaderElectionB2Fuel, found]
      exact ⟨standalone_valid_header_scalar_lookup _ memo models key value found, models⟩
    | none =>
      rw [standaloneValidHeaderElectionB2Fuel, found]
      by_cases empty : key.snd.fst + key.snd.snd = 0
      · rw [ite_eq_left empty]
        have correct := standalone_valid_header_election_b2_no_colors ordinary correction key empty
        exact ⟨correct, standalone_valid_header_scalar_store_models _ memo models key _ correct⟩
      · rw [ite_eq_right empty]
        by_cases zero : key.fst = 0
        · rw [ite_eq_left zero]
          have correct := standalone_valid_header_election_b2_zero_vertices ordinary correction key zero empty
          exact ⟨correct, standalone_valid_header_scalar_store_models _ memo models key 0 correct⟩
        · rw [ite_eq_right zero]
          have terms := standalone_valid_header_scalar_terms_models
            (standaloneValidHeaderElectionB2Row ordinary correction (standaloneValidHeaderElectionB2Fuel ordinary correction fuel) key)
            (fun _ value => value) (standaloneValidHeaderElectionB2Term ordinary correction key)
            (StandaloneValidHeaderElectionB2Models ordinary correction) (List.range' 1 key.fst)
            (fun m member state valid => by
              have bounds := List.mem_range'.mp member
              exact standalone_valid_header_election_b2_row_models ordinary correction key m (by omega) _
                (fun next proper current currentModels => ih next (by omega) current currentModels) state valid (by omega)) memo models
          have correct : (standaloneValidHeaderScalarTerms
              (standaloneValidHeaderElectionB2Row ordinary correction (standaloneValidHeaderElectionB2Fuel ordinary correction fuel) key)
              (fun _ value => value) (List.range' 1 key.fst) memo).fst = standaloneValidHeaderElectionB2Value ordinary correction key := by
            rw [terms.1]
            have counted := standalone_valid_header_election_b2_row_sum ordinary correction (key.fst - 1) key.snd.fst key.snd.snd
            rw [show key.fst - 1 + 1 = key.fst by omega] at counted
            exact counted
          exact ⟨correct, standalone_valid_header_scalar_store_models _ _ terms.2 key _ correct⟩

theorem standalone_valid_header_election_b2_fuel_stable (ordinary correction : Nat → Int) (left right : Nat)
    (key : StandaloneValidHeaderElectionB2Key) (enoughLeft : key.fst < left) (enoughRight : key.fst < right)
    (memo : StandaloneValidHeaderElectionB2Memo) :
    standaloneValidHeaderElectionB2Fuel ordinary correction left key memo = standaloneValidHeaderElectionB2Fuel ordinary correction right key memo := by
  induction left generalizing right key memo with
  | zero => omega
  | succ left ih =>
    cases right with
    | zero => omega
    | succ right =>
      cases found : memo.lookup key with
      | some value => simp only [standaloneValidHeaderElectionB2Fuel, found]
      | none =>
        simp only [standaloneValidHeaderElectionB2Fuel, found]
        by_cases empty : key.snd.fst + key.snd.snd = 0
        · rw [ite_eq_left empty, ite_eq_left empty]
        · rw [ite_eq_right empty, ite_eq_right empty]
          by_cases zero : key.fst = 0
          · rw [ite_eq_left zero, ite_eq_left zero]
          · rw [ite_eq_right zero, ite_eq_right zero]
            have same := standalone_valid_header_scalar_terms_congr
              (standaloneValidHeaderElectionB2Row ordinary correction (standaloneValidHeaderElectionB2Fuel ordinary correction left) key)
              (standaloneValidHeaderElectionB2Row ordinary correction (standaloneValidHeaderElectionB2Fuel ordinary correction right) key)
              (fun _ value => value) (List.range' 1 key.fst) (fun m member state => by
                have bounds := List.mem_range'.mp member
                exact standalone_valid_header_election_b2_row_congr ordinary correction _ _ key m
                  (fun next child current => ih right next (by omega) (by omega) current) state) memo
            rw [same]

def standaloneValidHeaderElectionB2Query (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (memo : StandaloneValidHeaderElectionB2Memo) : Int × StandaloneValidHeaderElectionB2Memo :=
  standaloneValidHeaderElectionB2Fuel ordinary correction (key.fst + 1) key memo

theorem standalone_valid_header_election_b2_source_equation (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (memo : StandaloneValidHeaderElectionB2Memo) :
    standaloneValidHeaderElectionB2Query ordinary correction key memo =
      match memo.lookup key with
      | some value => (value, memo)
      | none => if key.snd.fst + key.snd.snd = 0 then
          let value := if key.fst = 0 then 1 else 0
          (value, standaloneValidHeaderScalarStore key value memo)
        else if key.fst = 0 then (0, standaloneValidHeaderScalarStore key 0 memo) else
          let terms := standaloneValidHeaderScalarTerms
            (standaloneValidHeaderElectionB2Row ordinary correction (standaloneValidHeaderElectionB2Query ordinary correction) key)
            (fun _ value => value) (List.range' 1 key.fst) memo
          (terms.fst, standaloneValidHeaderScalarStore key terms.fst terms.snd) := by
  rw [standaloneValidHeaderElectionB2Query, standaloneValidHeaderElectionB2Fuel]
  cases found : memo.lookup key with
  | some value => rfl
  | none =>
    by_cases empty : key.snd.fst + key.snd.snd = 0
    · rw [ite_eq_left empty, ite_eq_left empty]
    · rw [ite_eq_right empty, ite_eq_right empty]
      by_cases zero : key.fst = 0
      · rw [ite_eq_left zero, ite_eq_left zero]
      · rw [ite_eq_right zero, ite_eq_right zero]
        dsimp only
        have same := standalone_valid_header_scalar_terms_congr
          (standaloneValidHeaderElectionB2Row ordinary correction (standaloneValidHeaderElectionB2Fuel ordinary correction key.fst) key)
          (standaloneValidHeaderElectionB2Row ordinary correction (standaloneValidHeaderElectionB2Query ordinary correction) key)
          (fun _ value => value) (List.range' 1 key.fst) (fun m member state => by
            have bounds := List.mem_range'.mp member
            exact standalone_valid_header_election_b2_row_congr ordinary correction _ _ key m
              (fun next child current => standalone_valid_header_election_b2_fuel_stable ordinary correction key.fst
                (next.fst + 1) next (by omega) (Nat.lt_succ_self _) current) state) memo
        rw [same]

theorem standalone_valid_header_election_b2_query_models (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (memo : StandaloneValidHeaderElectionB2Memo)
    (models : StandaloneValidHeaderElectionB2Models ordinary correction memo) :
    (standaloneValidHeaderElectionB2Query ordinary correction key memo).fst = standaloneValidHeaderElectionB2Value ordinary correction key ∧
      StandaloneValidHeaderElectionB2Models ordinary correction (standaloneValidHeaderElectionB2Query ordinary correction key memo).snd :=
  standalone_valid_header_election_b2_fuel_models ordinary correction _ key (Nat.lt_succ_self _) memo models

theorem standalone_valid_header_election_b2_query_native (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (memo : StandaloneValidHeaderElectionB2Memo)
    (models : StandaloneValidHeaderElectionB2Models ordinary correction memo) :
    (standaloneValidHeaderElectionB2Query ordinary correction key memo).fst =
      signedColoredPartitionTable ordinary correction key.fst key.snd.fst key.snd.snd :=
  (standalone_valid_header_election_b2_query_models ordinary correction key memo models).1.trans
    (signed_colored_partition_table_exact ordinary correction key.fst key.snd.fst key.snd.snd).symm

end ReducibleFlow.Formal

