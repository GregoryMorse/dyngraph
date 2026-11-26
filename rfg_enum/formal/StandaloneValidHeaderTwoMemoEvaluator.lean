module
public import StandaloneValidHeaderTwoMemoLoops

@[expose] public section

/-! Own recursive unbounded scalar memo execution. Hits preserve state;
misses call cached children in actual assembly order before parent store.
Only successful scalar returns are cached. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderTwoMemoQuery : Nat → StandaloneValidHeaderTwoMemoQuery
  | 0, key, memo => (memo.lookup key, memo)
  | fuel + 1, key, memo =>
    match memo.lookup key with
    | some value => (some value, memo)
    | none =>
      let fresh := standaloneValidHeaderTwoMemoFresh (standaloneValidHeaderTwoMemoQuery fuel) key memo
      match fresh.fst with
      | none => (none, fresh.snd)
      | some value => (some value, standaloneValidHeaderTwoMemoStore key value fresh.snd)

theorem standalone_valid_header_two_memo_query_models (fuel : Nat) (key : StandaloneValidHeaderTwoKey)
    (enough : key.snd.snd.length < fuel) (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst) (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (memo : StandaloneValidHeaderTwoMemo) (models : StandaloneValidHeaderTwoMemoModels memo) :
    (standaloneValidHeaderTwoMemoQuery fuel key memo).fst = some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) ∧
      StandaloneValidHeaderTwoMemoModels (standaloneValidHeaderTwoMemoQuery fuel key memo).snd := by
  induction fuel generalizing key memo with
  | zero => omega
  | succ fuel ih =>
    cases found : memo.lookup key with
    | some value =>
      have correct := standalone_valid_header_two_memo_lookup memo models key value found
      simp only [standaloneValidHeaderTwoMemoQuery, found]
      exact ⟨congrArg some correct, models⟩
    | none =>
      have callback : StandaloneValidHeaderTwoMemoCallback key.snd.snd.length (standaloneValidHeaderTwoMemoQuery fuel) := by
        intro word smaller childPositive childOrdered sorted current valid
        exact ih word (by omega) childPositive childOrdered sorted current valid
      have fresh := standalone_valid_header_two_memo_fresh_models (standaloneValidHeaderTwoMemoQuery fuel)
        key positive orderedRoots ordered callback memo models
      rw [standaloneValidHeaderTwoMemoQuery, found]
      dsimp only
      rw [fresh.1]
      exact ⟨rfl, standalone_valid_header_two_memo_store_models _ fresh.2 key _ positive orderedRoots ordered rfl⟩

theorem standalone_valid_header_two_memo_cache_hit (fuel : Nat) (key : StandaloneValidHeaderTwoKey)
    (memo : StandaloneValidHeaderTwoMemo) (value : Int) (found : memo.lookup key = some value) :
    standaloneValidHeaderTwoMemoQuery fuel key memo = (some value, memo) := by
  cases fuel <;> simp only [standaloneValidHeaderTwoMemoQuery, found]

theorem standalone_valid_header_two_memo_parent_present (fuel : Nat) (key : StandaloneValidHeaderTwoKey)
    (memo : StandaloneValidHeaderTwoMemo) (value : Int)
    (success : (standaloneValidHeaderTwoMemoQuery fuel key memo).fst = some value) :
    (standaloneValidHeaderTwoMemoQuery fuel key memo).snd.lookup key = some value := by
  cases fuel with
  | zero => exact success
  | succ fuel =>
    cases found : memo.lookup key with
    | some stored =>
      simp only [standaloneValidHeaderTwoMemoQuery, found] at success ⊢
      exact success
    | none =>
      simp only [standaloneValidHeaderTwoMemoQuery, found] at success ⊢
      cases fresh : (standaloneValidHeaderTwoMemoFresh (standaloneValidHeaderTwoMemoQuery fuel) key memo).fst with
      | none => simp only [fresh] at success; cases success
      | some stored =>
        simp only [fresh] at success ⊢
        exact (standalone_valid_header_two_memo_store_getter _ key stored).trans success

theorem standalone_valid_header_two_memo_fuel_stable (fuel other : Nat) (key : StandaloneValidHeaderTwoKey)
    (enough : key.snd.snd.length < fuel) (otherEnough : key.snd.snd.length < other)
    (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst) (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (memo : StandaloneValidHeaderTwoMemo) :
    standaloneValidHeaderTwoMemoQuery fuel key memo = standaloneValidHeaderTwoMemoQuery other key memo := by
  induction fuel generalizing other key memo with
  | zero => omega
  | succ fuel ih =>
    cases other with
    | zero => omega
    | succ other =>
      cases found : memo.lookup key with
      | some value => simp only [standaloneValidHeaderTwoMemoQuery, found]
      | none =>
        have same := standalone_valid_header_two_memo_fresh_congr (standaloneValidHeaderTwoMemoQuery fuel)
          (standaloneValidHeaderTwoMemoQuery other) key (by
            intro entry member proper current
            have strict := standalone_valid_header_two_proper_child_strict key.fst key.snd.fst key.snd.snd entry member proper
            have roots := standalone_valid_header_two_child_positive_ordered key.fst key.snd.fst key.snd.snd positive (by omega) entry member
            exact ih other entry.fst (by omega) (by omega)
              roots.1 roots.2
              (standalone_valid_header_two_child_sorted key.fst key.snd.fst key.snd.snd entry member) current) memo
        simp only [standaloneValidHeaderTwoMemoQuery, found, same]

def standaloneValidHeaderTwoSourceQuery (key : StandaloneValidHeaderTwoKey) (memo : StandaloneValidHeaderTwoMemo) :
    Option Int × StandaloneValidHeaderTwoMemo :=
  standaloneValidHeaderTwoMemoQuery (key.snd.snd.length + 1) key memo

theorem standalone_valid_header_two_source_query_models (key : StandaloneValidHeaderTwoKey)
    (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst) (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (memo : StandaloneValidHeaderTwoMemo) (models : StandaloneValidHeaderTwoMemoModels memo) :
    (standaloneValidHeaderTwoSourceQuery key memo).fst = some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) ∧
      StandaloneValidHeaderTwoMemoModels (standaloneValidHeaderTwoSourceQuery key memo).snd :=
  standalone_valid_header_two_memo_query_models _ key (by omega) positive orderedRoots ordered memo models

theorem standalone_valid_header_two_source_cold_count (key : StandaloneValidHeaderTwoKey)
    (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst) (ordered : sortedMassList key.snd.snd = key.snd.snd) :
    (standaloneValidHeaderTwoSourceQuery key []).fst = some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) ∧
      StandaloneValidHeaderTwoMemoModels (standaloneValidHeaderTwoSourceQuery key []).snd :=
  standalone_valid_header_two_source_query_models key positive orderedRoots ordered [] standalone_valid_header_two_memo_empty_models

theorem standalone_valid_header_two_source_actual_cached_recursion (key : StandaloneValidHeaderTwoKey)
    (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst)
    (memo : StandaloneValidHeaderTwoMemo) :
    standaloneValidHeaderTwoSourceQuery key memo =
      match memo.lookup key with
      | some value => (some value, memo)
      | none =>
        let fresh := standaloneValidHeaderTwoMemoFresh standaloneValidHeaderTwoSourceQuery key memo
        match fresh.fst with
        | none => (none, fresh.snd)
        | some value => (some value, standaloneValidHeaderTwoMemoStore key value fresh.snd) := by
  change standaloneValidHeaderTwoMemoQuery (key.snd.snd.length + 1) key memo = _
  rw [standaloneValidHeaderTwoMemoQuery]
  cases found : memo.lookup key with
  | some value => rfl
  | none =>
    have same := standalone_valid_header_two_memo_fresh_congr (standaloneValidHeaderTwoMemoQuery key.snd.snd.length)
      standaloneValidHeaderTwoSourceQuery key (by
        intro entry member proper current
        have strict := standalone_valid_header_two_proper_child_strict key.fst key.snd.fst key.snd.snd entry member proper
        have roots := standalone_valid_header_two_child_positive_ordered key.fst key.snd.fst key.snd.snd positive (by omega) entry member
        exact standalone_valid_header_two_memo_fuel_stable key.snd.snd.length (entry.fst.snd.snd.length + 1) entry.fst
          (by omega) (by omega) roots.1 roots.2
          (standalone_valid_header_two_child_sorted key.fst key.snd.fst key.snd.snd entry member) current) memo
    rw [same]

theorem standalone_valid_header_two_source_repeat (key : StandaloneValidHeaderTwoKey)
    (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst) (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (memo : StandaloneValidHeaderTwoMemo) (models : StandaloneValidHeaderTwoMemoModels memo) :
    standaloneValidHeaderTwoSourceQuery key (standaloneValidHeaderTwoSourceQuery key memo).snd =
      standaloneValidHeaderTwoSourceQuery key memo := by
  have correct := (standalone_valid_header_two_source_query_models key positive orderedRoots ordered memo models).1
  have present := standalone_valid_header_two_memo_parent_present (key.snd.snd.length + 1) key memo _ correct
  have hit := standalone_valid_header_two_memo_cache_hit (key.snd.snd.length + 1) key _ _ present
  change standaloneValidHeaderTwoMemoQuery (key.snd.snd.length + 1) key
    (standaloneValidHeaderTwoMemoQuery (key.snd.snd.length + 1) key memo).snd =
      standaloneValidHeaderTwoMemoQuery (key.snd.snd.length + 1) key memo
  rw [hit]
  exact Prod.ext correct.symm rfl

def standaloneValidHeaderTwoSourceRequests : List StandaloneValidHeaderTwoKey → StandaloneValidHeaderTwoMemo →
    List (Option Int) × StandaloneValidHeaderTwoMemo
  | [], memo => ([], memo)
  | word :: words, memo =>
    let first := standaloneValidHeaderTwoSourceQuery word memo
    let later := standaloneValidHeaderTwoSourceRequests words first.snd
    (first.fst :: later.fst, later.snd)

theorem standalone_valid_header_two_source_requests_models (words : List StandaloneValidHeaderTwoKey)
    (domain : ∀ word ∈ words, 0 < word.fst ∧ word.fst ≤ word.snd.fst ∧ sortedMassList word.snd.snd = word.snd.snd)
    (memo : StandaloneValidHeaderTwoMemo) (models : StandaloneValidHeaderTwoMemoModels memo) :
    (standaloneValidHeaderTwoSourceRequests words memo).fst = words.map (fun word => some (listTwoHeaderMass word.fst word.snd.fst word.snd.snd : Int)) ∧
      StandaloneValidHeaderTwoMemoModels (standaloneValidHeaderTwoSourceRequests words memo).snd := by
  induction words generalizing memo with
  | nil => exact ⟨rfl, models⟩
  | cons word words ih =>
    have allowed := domain word (List.mem_cons_self)
    have first := standalone_valid_header_two_source_query_models word allowed.1 allowed.2.1 allowed.2.2 memo models
    have later := ih (fun key member => domain key (List.mem_cons_of_mem word member)) _ first.2
    constructor
    · change (standaloneValidHeaderTwoSourceQuery word memo).fst ::
        (standaloneValidHeaderTwoSourceRequests words _).fst = _
      rw [first.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_two_source_cold_requests (words : List StandaloneValidHeaderTwoKey)
    (domain : ∀ word ∈ words, 0 < word.fst ∧ word.fst ≤ word.snd.fst ∧ sortedMassList word.snd.snd = word.snd.snd) :
    (standaloneValidHeaderTwoSourceRequests words []).fst = words.map (fun word => some (listTwoHeaderMass word.fst word.snd.fst word.snd.snd : Int)) ∧
      StandaloneValidHeaderTwoMemoModels (standaloneValidHeaderTwoSourceRequests words []).snd :=
  standalone_valid_header_two_source_requests_models words domain [] standalone_valid_header_two_memo_empty_models

theorem standalone_valid_header_two_source_cold_native (key : StandaloneValidHeaderTwoKey)
    (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst) (ordered : sortedMassList key.snd.snd = key.snd.snd) :
    (standaloneValidHeaderTwoSourceQuery key []).fst = some (compactTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) := by
  rw [compact_two_header_mass_exact]
  exact (standalone_valid_header_two_source_cold_count key positive orderedRoots ordered).1

theorem standalone_valid_header_two_memo_query_keep_keys (fuel : Nat) (parent : StandaloneValidHeaderTwoKey)
    (memo : StandaloneValidHeaderTwoMemo) (key : StandaloneValidHeaderTwoKey) (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderTwoMemoQuery fuel parent memo).snd.map Prod.fst := by
  induction fuel generalizing parent memo key with
  | zero => exact member
  | succ fuel ih =>
    cases found : memo.lookup parent with
    | some value => simp only [standaloneValidHeaderTwoMemoQuery, found]; exact member
    | none =>
      have kept := standalone_valid_header_two_memo_fresh_keep_keys (standaloneValidHeaderTwoMemoQuery fuel)
        parent (fun entry _ _ current wanted inside => ih entry.fst current wanted inside) memo key member
      rw [standaloneValidHeaderTwoMemoQuery, found]
      dsimp only
      cases result : (standaloneValidHeaderTwoMemoFresh (standaloneValidHeaderTwoMemoQuery fuel) parent memo).fst with
      | none => exact kept
      | some value => exact standalone_valid_header_two_memo_store_keeps_key _ parent key value kept

theorem standalone_valid_header_two_source_requests_keep_keys (words : List StandaloneValidHeaderTwoKey)
    (memo : StandaloneValidHeaderTwoMemo) (key : StandaloneValidHeaderTwoKey) (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderTwoSourceRequests words memo).snd.map Prod.fst := by
  induction words generalizing memo with
  | nil => exact member
  | cons word words ih =>
    have first := standalone_valid_header_two_memo_query_keep_keys (word.snd.snd.length + 1) word memo key member
    exact ih _ first

theorem standalone_valid_header_two_source_requests_all_present (words : List StandaloneValidHeaderTwoKey)
    (domain : ∀ word ∈ words, 0 < word.fst ∧ word.fst ≤ word.snd.fst ∧ sortedMassList word.snd.snd = word.snd.snd)
    (memo : StandaloneValidHeaderTwoMemo) (models : StandaloneValidHeaderTwoMemoModels memo)
    (key : StandaloneValidHeaderTwoKey) (member : key ∈ words) :
    key ∈ (standaloneValidHeaderTwoSourceRequests words memo).snd.map Prod.fst := by
  induction words generalizing memo with
  | nil => cases member
  | cons word words ih =>
    have allowed := domain word (List.mem_cons_self)
    have first := standalone_valid_header_two_source_query_models word allowed.1 allowed.2.1 allowed.2.2 memo models
    have tailDomain : ∀ next ∈ words, 0 < next.fst ∧ next.fst ≤ next.snd.fst ∧ sortedMassList next.snd.snd = next.snd.snd :=
      fun next inside => domain next (List.mem_cons_of_mem word inside)
    rcases List.mem_cons.mp member with same | later
    · subst key
      have present := standalone_valid_header_two_memo_parent_present (word.snd.snd.length + 1) word memo _ first.1
      have inside : word ∈ (standaloneValidHeaderTwoSourceQuery word memo).snd.map Prod.fst := by
        obtain ⟨before, after, equal, _⟩ := List.lookup_eq_some_iff.mp present
        apply List.mem_map.mpr
        refine ⟨(word, (listTwoHeaderMass word.fst word.snd.fst word.snd.snd : Int)), ?_, rfl⟩
        change (word, (listTwoHeaderMass word.fst word.snd.fst word.snd.snd : Int)) ∈ (standaloneValidHeaderTwoMemoQuery (word.snd.snd.length + 1) word memo).snd
        rw [equal]
        simp
      exact standalone_valid_header_two_source_requests_keep_keys words _ word inside
    · exact ih tailDomain _ first.2 later

theorem standalone_valid_header_two_source_history_lookup (words : List StandaloneValidHeaderTwoKey)
    (domain : ∀ word ∈ words, 0 < word.fst ∧ word.fst ≤ word.snd.fst ∧ sortedMassList word.snd.snd = word.snd.snd)
    (memo : StandaloneValidHeaderTwoMemo) (models : StandaloneValidHeaderTwoMemoModels memo)
    (key : StandaloneValidHeaderTwoKey) (member : key ∈ words) :
    (standaloneValidHeaderTwoSourceRequests words memo).snd.lookup key = some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) :=
  standalone_valid_header_two_memo_present_lookup _
    (standalone_valid_header_two_source_requests_models words domain memo models).2 key
    (standalone_valid_header_two_source_requests_all_present words domain memo models key member)

theorem standalone_valid_header_two_source_cold_history_lookup (words : List StandaloneValidHeaderTwoKey)
    (domain : ∀ word ∈ words, 0 < word.fst ∧ word.fst ≤ word.snd.fst ∧ sortedMassList word.snd.snd = word.snd.snd)
    (key : StandaloneValidHeaderTwoKey) (member : key ∈ words) :
    (standaloneValidHeaderTwoSourceRequests words []).snd.lookup key = some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) :=
  standalone_valid_header_two_source_history_lookup words domain [] standalone_valid_header_two_memo_empty_models key member

end ReducibleFlow.Formal

