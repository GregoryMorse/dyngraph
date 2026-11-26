module
public import StandaloneValidHeaderTerminalMemoLoops

@[expose] public section

/-! Genuine recursive unbounded memo execution. A hit returns the entire
stored table without changing state. A miss threads all actual child calls
before writing its parent key. Every sufficient bound gives the original
native table; arbitrary cold/warm request histories derive cache validity. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderTerminalMemoQuery : Nat → StandaloneValidHeaderTerminalMemoQuery
  | 0, a, b, ordinary, memo => ((memo.lookup (a, b, ordinary)).getD [], memo)
  | fuel + 1, a, b, ordinary, memo =>
    match memo.lookup (a, b, ordinary) with
    | some table => (table, memo)
    | none =>
      let fresh := standaloneValidHeaderTerminalMemoFresh (standaloneValidHeaderTerminalMemoQuery fuel) a b ordinary memo
      (fresh.fst, standaloneValidHeaderTerminalMemoStore (a, b, ordinary) fresh.fst fresh.snd)

theorem standalone_valid_header_terminal_memo_query_models (fuel a b : Nat) (ordinary : List Nat)
    (enough : ordinary.length < fuel) (memo : StandaloneValidHeaderTerminalMemo)
    (models : StandaloneValidHeaderTerminalMemoModels memo) :
    (standaloneValidHeaderTerminalMemoQuery fuel a b ordinary memo).fst = standaloneValidHeaderTerminal a b ordinary ∧
      StandaloneValidHeaderTerminalMemoModels (standaloneValidHeaderTerminalMemoQuery fuel a b ordinary memo).snd := by
  induction fuel generalizing a b ordinary memo with
  | zero => omega
  | succ fuel ih =>
    cases found : memo.lookup (a, b, ordinary) with
    | some table =>
      simp only [standaloneValidHeaderTerminalMemoQuery, found]
      exact ⟨standalone_valid_header_terminal_memo_lookup memo models (a, b, ordinary) table found, models⟩
    | none =>
      have callback : StandaloneValidHeaderTerminalMemoCallback ordinary.length
          (standaloneValidHeaderTerminalMemoQuery fuel) := by
        intro entry marked inner smaller current valid
        exact ih entry marked inner (by omega) current valid
      have fresh := standalone_valid_header_terminal_memo_fresh_models
        (standaloneValidHeaderTerminalMemoQuery fuel) a b ordinary callback memo models
      have correct := fresh.1.trans (standalone_valid_header_terminal_actual_recursion a b ordinary).symm
      simp only [standaloneValidHeaderTerminalMemoQuery, found]
      exact ⟨correct, standalone_valid_header_terminal_memo_store_models _ fresh.2 (a, b, ordinary) _ correct⟩

theorem standalone_valid_header_terminal_memo_cache_hit (fuel a b : Nat) (ordinary : List Nat)
    (memo : StandaloneValidHeaderTerminalMemo) (table : FiniteWeightedTable Nat)
    (found : memo.lookup (a, b, ordinary) = some table) :
    standaloneValidHeaderTerminalMemoQuery fuel a b ordinary memo = (table, memo) := by
  cases fuel <;> simp only [standaloneValidHeaderTerminalMemoQuery, found, Option.getD_some]

theorem standalone_valid_header_terminal_memo_parent_present (fuel a b : Nat) (ordinary : List Nat)
    (enough : ordinary.length < fuel) (memo : StandaloneValidHeaderTerminalMemo) :
    (standaloneValidHeaderTerminalMemoQuery fuel a b ordinary memo).snd.lookup (a, b, ordinary) =
      some (standaloneValidHeaderTerminalMemoQuery fuel a b ordinary memo).fst := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases found : memo.lookup (a, b, ordinary) with
    | some table => simp only [standaloneValidHeaderTerminalMemoQuery, found]
    | none =>
      simp only [standaloneValidHeaderTerminalMemoQuery, found]
      exact standalone_valid_header_terminal_memo_store_getter _ _ _

def standaloneValidHeaderTerminalSourceQuery (a b : Nat) (ordinary : List Nat)
    (memo : StandaloneValidHeaderTerminalMemo) : FiniteWeightedTable Nat × StandaloneValidHeaderTerminalMemo :=
  standaloneValidHeaderTerminalMemoQuery (ordinary.length + 1) a b ordinary memo

theorem standalone_valid_header_terminal_source_query_models (a b : Nat) (ordinary : List Nat)
    (memo : StandaloneValidHeaderTerminalMemo) (models : StandaloneValidHeaderTerminalMemoModels memo) :
    (standaloneValidHeaderTerminalSourceQuery a b ordinary memo).fst = standaloneValidHeaderTerminal a b ordinary ∧
      StandaloneValidHeaderTerminalMemoModels (standaloneValidHeaderTerminalSourceQuery a b ordinary memo).snd :=
  standalone_valid_header_terminal_memo_query_models (ordinary.length + 1) a b ordinary (by omega) memo models

theorem standalone_valid_header_terminal_source_cold_entire (a b : Nat) (ordinary : List Nat) :
    (standaloneValidHeaderTerminalSourceQuery a b ordinary []).fst = standaloneValidHeaderTerminal a b ordinary ∧
      StandaloneValidHeaderTerminalMemoModels (standaloneValidHeaderTerminalSourceQuery a b ordinary []).snd :=
  standalone_valid_header_terminal_source_query_models a b ordinary [] standalone_valid_header_terminal_memo_empty_models

theorem standalone_valid_header_terminal_source_cached_every_key (a b : Nat) (ordinary : List Nat) (p : Nat)
    (memo : StandaloneValidHeaderTerminalMemo) (models : StandaloneValidHeaderTerminalMemoModels memo) :
    standaloneCfgDictionaryRead (standaloneValidHeaderTerminalSourceQuery a b ordinary memo).fst p =
      (listTerminalPredecessorMassClass a b ordinary p : Int) := by
  rw [(standalone_valid_header_terminal_source_query_models a b ordinary memo models).1]
  exact standalone_valid_header_terminal_native_getter a b ordinary p

theorem standalone_valid_header_terminal_source_cached_values_total (a b : Nat) (ordinary : List Nat)
    (memo : StandaloneValidHeaderTerminalMemo) (models : StandaloneValidHeaderTerminalMemoModels memo) :
    (((standaloneValidHeaderTerminalSourceQuery a b ordinary memo).fst).map Prod.snd).sum =
      (listTwoRootTerminalMass a b ordinary : Int) := by
  rw [(standalone_valid_header_terminal_source_query_models a b ordinary memo models).1]
  exact standalone_valid_header_terminal_native_values_total a b ordinary

theorem standalone_valid_header_terminal_source_repeat (a b : Nat) (ordinary : List Nat)
    (memo : StandaloneValidHeaderTerminalMemo) :
    standaloneValidHeaderTerminalSourceQuery a b ordinary (standaloneValidHeaderTerminalSourceQuery a b ordinary memo).snd =
      standaloneValidHeaderTerminalSourceQuery a b ordinary memo := by
  have found := standalone_valid_header_terminal_memo_parent_present (ordinary.length + 1) a b ordinary (by omega) memo
  exact (standalone_valid_header_terminal_memo_cache_hit (ordinary.length + 1) a b ordinary _ _ found).trans
    (Prod.eta _)

def standaloneValidHeaderTerminalSourceRequests : List StandaloneValidHeaderTerminalKey →
    StandaloneValidHeaderTerminalMemo → List (FiniteWeightedTable Nat) × StandaloneValidHeaderTerminalMemo
  | [], memo => ([], memo)
  | key :: keys, memo =>
    let first := standaloneValidHeaderTerminalSourceQuery key.fst key.snd.fst key.snd.snd memo
    let later := standaloneValidHeaderTerminalSourceRequests keys first.snd
    (first.fst :: later.fst, later.snd)

theorem standalone_valid_header_terminal_source_requests_models (keys : List StandaloneValidHeaderTerminalKey)
    (memo : StandaloneValidHeaderTerminalMemo) (models : StandaloneValidHeaderTerminalMemoModels memo) :
    (standaloneValidHeaderTerminalSourceRequests keys memo).fst =
      keys.map (fun key => standaloneValidHeaderTerminal key.fst key.snd.fst key.snd.snd) ∧
    StandaloneValidHeaderTerminalMemoModels (standaloneValidHeaderTerminalSourceRequests keys memo).snd := by
  induction keys generalizing memo with
  | nil => exact ⟨rfl, models⟩
  | cons key keys ih =>
    have first := standalone_valid_header_terminal_source_query_models key.fst key.snd.fst key.snd.snd memo models
    have later := ih (standaloneValidHeaderTerminalSourceQuery key.fst key.snd.fst key.snd.snd memo).snd first.2
    constructor
    · change (standaloneValidHeaderTerminalSourceQuery key.fst key.snd.fst key.snd.snd memo).fst ::
        (standaloneValidHeaderTerminalSourceRequests keys _).fst = _
      rw [first.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_terminal_source_cold_requests (keys : List StandaloneValidHeaderTerminalKey) :
    (standaloneValidHeaderTerminalSourceRequests keys []).fst =
      keys.map (fun key => standaloneValidHeaderTerminal key.fst key.snd.fst key.snd.snd) ∧
    StandaloneValidHeaderTerminalMemoModels (standaloneValidHeaderTerminalSourceRequests keys []).snd :=
  standalone_valid_header_terminal_source_requests_models keys [] standalone_valid_header_terminal_memo_empty_models

theorem standalone_valid_header_terminal_memo_query_keeps_keys (fuel a b : Nat) (ordinary : List Nat)
    (memo : StandaloneValidHeaderTerminalMemo) (key : StandaloneValidHeaderTerminalKey)
    (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderTerminalMemoQuery fuel a b ordinary memo).snd.map Prod.fst := by
  induction fuel generalizing a b ordinary memo key with
  | zero => exact member
  | succ fuel ih =>
    cases found : memo.lookup (a, b, ordinary) with
    | some table => simp only [standaloneValidHeaderTerminalMemoQuery, found]; exact member
    | none =>
      have callback : StandaloneValidHeaderTerminalMemoKeepsKeys ordinary.length
          (standaloneValidHeaderTerminalMemoQuery fuel) := by
        intro entry marked inner _ current wanted inside
        exact ih entry marked inner current wanted inside
      have fresh := standalone_valid_header_terminal_memo_fresh_keeps_keys
        (standaloneValidHeaderTerminalMemoQuery fuel) a b ordinary callback memo key member
      simp only [standaloneValidHeaderTerminalMemoQuery, found]
      exact standalone_valid_header_terminal_memo_store_keeps_key _ (a, b, ordinary) key _ fresh

theorem standalone_valid_header_terminal_memo_fuel_stable (fuel other a b : Nat) (ordinary : List Nat)
    (enough : ordinary.length < fuel) (otherEnough : ordinary.length < other)
    (memo : StandaloneValidHeaderTerminalMemo) :
    standaloneValidHeaderTerminalMemoQuery fuel a b ordinary memo =
      standaloneValidHeaderTerminalMemoQuery other a b ordinary memo := by
  induction fuel generalizing other a b ordinary memo with
  | zero => omega
  | succ fuel ih =>
    cases other with
    | zero => omega
    | succ other =>
      cases found : memo.lookup (a, b, ordinary) with
      | some table => simp only [standaloneValidHeaderTerminalMemoQuery, found]
      | none =>
        have same := standalone_valid_header_terminal_memo_fresh_congr
          (standaloneValidHeaderTerminalMemoQuery fuel) (standaloneValidHeaderTerminalMemoQuery other) a b ordinary
          (fun root rootMember choice choiceMember current => by
            have smaller := standalone_valid_header_terminal_child_strict ordinary root rootMember choice choiceMember
            exact ih other root.fst b choice.fst (by omega) (by omega) current) memo
        simp only [standaloneValidHeaderTerminalMemoQuery, found, same]

theorem standalone_valid_header_terminal_source_actual_cached_recursion (a b : Nat) (ordinary : List Nat)
    (memo : StandaloneValidHeaderTerminalMemo) :
    standaloneValidHeaderTerminalSourceQuery a b ordinary memo =
      match memo.lookup (a, b, ordinary) with
      | some table => (table, memo)
      | none =>
        let fresh := standaloneValidHeaderTerminalMemoFresh standaloneValidHeaderTerminalSourceQuery a b ordinary memo
        (fresh.fst, standaloneValidHeaderTerminalMemoStore (a, b, ordinary) fresh.fst fresh.snd) := by
  change standaloneValidHeaderTerminalMemoQuery (ordinary.length + 1) a b ordinary memo = _
  rw [standaloneValidHeaderTerminalMemoQuery]
  cases found : memo.lookup (a, b, ordinary) with
  | some table => rfl
  | none =>
    have same := standalone_valid_header_terminal_memo_fresh_congr
      (standaloneValidHeaderTerminalMemoQuery ordinary.length) standaloneValidHeaderTerminalSourceQuery a b ordinary
      (fun root rootMember choice choiceMember current => by
        have smaller := standalone_valid_header_terminal_child_strict ordinary root rootMember choice choiceMember
        exact standalone_valid_header_terminal_memo_fuel_stable ordinary.length (choice.fst.length + 1)
          root.fst b choice.fst smaller (by omega) current) memo
    rw [same]

theorem standalone_valid_header_terminal_source_requests_keep_keys (keys : List StandaloneValidHeaderTerminalKey)
    (memo : StandaloneValidHeaderTerminalMemo) (key : StandaloneValidHeaderTerminalKey)
    (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderTerminalSourceRequests keys memo).snd.map Prod.fst := by
  induction keys generalizing memo with
  | nil => exact member
  | cons stamp keys ih =>
    have first := standalone_valid_header_terminal_memo_query_keeps_keys (stamp.snd.snd.length + 1)
      stamp.fst stamp.snd.fst stamp.snd.snd memo key member
    exact ih (standaloneValidHeaderTerminalSourceQuery stamp.fst stamp.snd.fst stamp.snd.snd memo).snd first

theorem standalone_valid_header_terminal_source_requests_all_present (keys : List StandaloneValidHeaderTerminalKey)
    (memo : StandaloneValidHeaderTerminalMemo) (key : StandaloneValidHeaderTerminalKey) (member : key ∈ keys) :
    key ∈ (standaloneValidHeaderTerminalSourceRequests keys memo).snd.map Prod.fst := by
  induction keys generalizing memo with
  | nil => cases member
  | cons stamp keys ih =>
    rcases List.mem_cons.mp member with same | later
    · rw [same]
      have found := standalone_valid_header_terminal_memo_parent_present (stamp.snd.snd.length + 1)
        stamp.fst stamp.snd.fst stamp.snd.snd (by omega) memo
      change (standaloneValidHeaderTerminalSourceQuery stamp.fst stamp.snd.fst stamp.snd.snd memo).snd.lookup stamp =
        some (standaloneValidHeaderTerminalSourceQuery stamp.fst stamp.snd.fst stamp.snd.snd memo).fst at found
      obtain ⟨before, after, equation, _⟩ := List.lookup_eq_some_iff.mp found
      have present : stamp ∈ (standaloneValidHeaderTerminalSourceQuery stamp.fst stamp.snd.fst stamp.snd.snd memo).snd.map Prod.fst :=
        List.mem_map.mpr ⟨(stamp, (standaloneValidHeaderTerminalSourceQuery stamp.fst stamp.snd.fst stamp.snd.snd memo).fst),
          by rw [equation]; simp, rfl⟩
      exact standalone_valid_header_terminal_source_requests_keep_keys keys _ stamp present
    · exact ih (standaloneValidHeaderTerminalSourceQuery stamp.fst stamp.snd.fst stamp.snd.snd memo).snd later

theorem standalone_valid_header_terminal_source_history_lookup (keys : List StandaloneValidHeaderTerminalKey)
    (memo : StandaloneValidHeaderTerminalMemo) (models : StandaloneValidHeaderTerminalMemoModels memo)
    (key : StandaloneValidHeaderTerminalKey) (member : key ∈ keys) :
    (standaloneValidHeaderTerminalSourceRequests keys memo).snd.lookup key =
      some (standaloneValidHeaderTerminal key.fst key.snd.fst key.snd.snd) := by
  have valid := (standalone_valid_header_terminal_source_requests_models keys memo models).2
  have present := standalone_valid_header_terminal_source_requests_all_present keys memo key member
  cases found : (standaloneValidHeaderTerminalSourceRequests keys memo).snd.lookup key with
  | none =>
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp present
    have impossible := List.lookup_eq_none_iff.mp found entry inside
    simp only [same, bne_self_eq_false] at impossible
    cases impossible
  | some table =>
    exact congrArg some (standalone_valid_header_terminal_memo_lookup _ valid key table found)

theorem standalone_valid_header_terminal_source_cold_native_getter (a b : Nat) (ordinary : List Nat) (p : Nat) :
    standaloneCfgDictionaryRead (standaloneValidHeaderTerminalSourceQuery a b ordinary []).fst p =
      (listTerminalPredecessorMassClass a b ordinary p : Int) :=
  standalone_valid_header_terminal_source_cached_every_key a b ordinary p [] standalone_valid_header_terminal_memo_empty_models

theorem standalone_valid_header_terminal_source_cold_native_total (a b : Nat) (ordinary : List Nat) :
    (((standaloneValidHeaderTerminalSourceQuery a b ordinary []).fst).map Prod.snd).sum =
      (listTwoRootTerminalMass a b ordinary : Int) :=
  standalone_valid_header_terminal_source_cached_values_total a b ordinary [] standalone_valid_header_terminal_memo_empty_models

theorem standalone_valid_header_terminal_source_cold_history_lookup (keys : List StandaloneValidHeaderTerminalKey)
    (key : StandaloneValidHeaderTerminalKey) (member : key ∈ keys) :
    (standaloneValidHeaderTerminalSourceRequests keys []).snd.lookup key =
      some (standaloneValidHeaderTerminal key.fst key.snd.fst key.snd.snd) :=
  standalone_valid_header_terminal_source_history_lookup keys [] standalone_valid_header_terminal_memo_empty_models key member

end ReducibleFlow.Formal

