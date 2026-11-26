module
public import StandaloneValidHeaderSomeMemoLoops

@[expose] public section

/-! Own recursive unbounded scalar memo execution. Hits preserve state;
misses call cached children in actual assembly order before parent store.
Only successful scalar returns are cached. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderSomeMemoQuery : Nat → StandaloneValidHeaderSomeMemoQuery
  | 0, weights, memo => (memo.lookup weights, memo)
  | fuel + 1, weights, memo =>
    match memo.lookup weights with
    | some value => (some value, memo)
    | none =>
      let fresh := standaloneValidHeaderSomeMemoFresh (standaloneValidHeaderSomeMemoQuery fuel) weights memo
      match fresh.fst with
      | none => (none, fresh.snd)
      | some value => (some value, standaloneValidHeaderSomeMemoStore weights value fresh.snd)

theorem standalone_valid_header_some_memo_query_models (fuel : Nat) (weights : List Nat)
    (enough : weights.length ≤ fuel) (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (memo : StandaloneValidHeaderSomeMemo) (models : StandaloneValidHeaderSomeMemoModels memo) :
    (standaloneValidHeaderSomeMemoQuery fuel weights memo).fst = some (listHeaderMass weights : Int) ∧
      StandaloneValidHeaderSomeMemoModels (standaloneValidHeaderSomeMemoQuery fuel weights memo).snd := by
  induction fuel generalizing weights memo with
  | zero => omega
  | succ fuel ih =>
    cases found : memo.lookup weights with
    | some value =>
      have correct := standalone_valid_header_some_memo_lookup memo models weights value found
      simp only [standaloneValidHeaderSomeMemoQuery, found]
      exact ⟨congrArg some correct, models⟩
    | none =>
      have callback : StandaloneValidHeaderSomeMemoCallback weights.length (standaloneValidHeaderSomeMemoQuery fuel) := by
        intro word smaller positive sorted current valid
        exact ih word (by omega) positive sorted current valid
      have fresh := standalone_valid_header_some_memo_fresh_models (standaloneValidHeaderSomeMemoQuery fuel)
        weights nonempty ordered callback memo models
      rw [standaloneValidHeaderSomeMemoQuery, found]
      dsimp only
      rw [fresh.1]
      exact ⟨rfl, standalone_valid_header_some_memo_store_models _ fresh.2 weights _ nonempty ordered rfl⟩

theorem standalone_valid_header_some_memo_cache_hit (fuel : Nat) (weights : List Nat)
    (memo : StandaloneValidHeaderSomeMemo) (value : Int) (found : memo.lookup weights = some value) :
    standaloneValidHeaderSomeMemoQuery fuel weights memo = (some value, memo) := by
  cases fuel <;> simp only [standaloneValidHeaderSomeMemoQuery, found]

theorem standalone_valid_header_some_memo_parent_present (fuel : Nat) (weights : List Nat)
    (memo : StandaloneValidHeaderSomeMemo) (value : Int)
    (success : (standaloneValidHeaderSomeMemoQuery fuel weights memo).fst = some value) :
    (standaloneValidHeaderSomeMemoQuery fuel weights memo).snd.lookup weights = some value := by
  cases fuel with
  | zero => exact success
  | succ fuel =>
    cases found : memo.lookup weights with
    | some stored =>
      simp only [standaloneValidHeaderSomeMemoQuery, found] at success ⊢
      exact success
    | none =>
      simp only [standaloneValidHeaderSomeMemoQuery, found] at success ⊢
      cases fresh : (standaloneValidHeaderSomeMemoFresh (standaloneValidHeaderSomeMemoQuery fuel) weights memo).fst with
      | none => simp only [fresh] at success; cases success
      | some stored =>
        simp only [fresh] at success ⊢
        exact (standalone_valid_header_some_memo_store_getter _ weights stored).trans success

theorem standalone_valid_header_some_memo_fuel_stable (fuel other : Nat) (weights : List Nat)
    (enough : weights.length ≤ fuel) (otherEnough : weights.length ≤ other)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (memo : StandaloneValidHeaderSomeMemo) :
    standaloneValidHeaderSomeMemoQuery fuel weights memo = standaloneValidHeaderSomeMemoQuery other weights memo := by
  induction fuel generalizing other weights memo with
  | zero => omega
  | succ fuel ih =>
    cases other with
    | zero => omega
    | succ other =>
      cases found : memo.lookup weights with
      | some value => simp only [standaloneValidHeaderSomeMemoQuery, found]
      | none =>
        have same := standalone_valid_header_some_memo_fresh_congr (standaloneValidHeaderSomeMemoQuery fuel)
          (standaloneValidHeaderSomeMemoQuery other) weights (by
            intro entry member proper current
            have strict := standalone_valid_header_some_proper_child_strict weights entry member proper
            exact ih other entry.fst (by omega) (by omega)
              (standalone_valid_header_some_child_nonempty weights nonempty entry member)
              (standalone_valid_header_some_child_sorted weights entry member) current) memo
        simp only [standaloneValidHeaderSomeMemoQuery, found, same]

def standaloneValidHeaderSomeSourceQuery (weights : List Nat) (memo : StandaloneValidHeaderSomeMemo) :
    Option Int × StandaloneValidHeaderSomeMemo :=
  standaloneValidHeaderSomeMemoQuery (weights.length + 1) weights memo

theorem standalone_valid_header_some_source_query_models (weights : List Nat)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (memo : StandaloneValidHeaderSomeMemo) (models : StandaloneValidHeaderSomeMemoModels memo) :
    (standaloneValidHeaderSomeSourceQuery weights memo).fst = some (listHeaderMass weights : Int) ∧
      StandaloneValidHeaderSomeMemoModels (standaloneValidHeaderSomeSourceQuery weights memo).snd :=
  standalone_valid_header_some_memo_query_models _ weights (by omega) nonempty ordered memo models

theorem standalone_valid_header_some_source_cold_count (weights : List Nat)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights) :
    (standaloneValidHeaderSomeSourceQuery weights []).fst = some (listHeaderMass weights : Int) ∧
      StandaloneValidHeaderSomeMemoModels (standaloneValidHeaderSomeSourceQuery weights []).snd :=
  standalone_valid_header_some_source_query_models weights nonempty ordered [] standalone_valid_header_some_memo_empty_models

theorem standalone_valid_header_some_source_actual_cached_recursion (weights : List Nat)
    (nonempty : 0 < weights.length)
    (memo : StandaloneValidHeaderSomeMemo) :
    standaloneValidHeaderSomeSourceQuery weights memo =
      match memo.lookup weights with
      | some value => (some value, memo)
      | none =>
        let fresh := standaloneValidHeaderSomeMemoFresh standaloneValidHeaderSomeSourceQuery weights memo
        match fresh.fst with
        | none => (none, fresh.snd)
        | some value => (some value, standaloneValidHeaderSomeMemoStore weights value fresh.snd) := by
  change standaloneValidHeaderSomeMemoQuery (weights.length + 1) weights memo = _
  rw [standaloneValidHeaderSomeMemoQuery]
  cases found : memo.lookup weights with
  | some value => rfl
  | none =>
    have same := standalone_valid_header_some_memo_fresh_congr (standaloneValidHeaderSomeMemoQuery weights.length)
      standaloneValidHeaderSomeSourceQuery weights (by
        intro entry member proper current
        have strict := standalone_valid_header_some_proper_child_strict weights entry member proper
        exact standalone_valid_header_some_memo_fuel_stable weights.length (entry.fst.length + 1) entry.fst
          (by omega) (by omega) (standalone_valid_header_some_child_nonempty weights nonempty entry member)
          (standalone_valid_header_some_child_sorted weights entry member) current) memo
    rw [same]

theorem standalone_valid_header_some_source_repeat (weights : List Nat)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (memo : StandaloneValidHeaderSomeMemo) (models : StandaloneValidHeaderSomeMemoModels memo) :
    standaloneValidHeaderSomeSourceQuery weights (standaloneValidHeaderSomeSourceQuery weights memo).snd =
      standaloneValidHeaderSomeSourceQuery weights memo := by
  have correct := (standalone_valid_header_some_source_query_models weights nonempty ordered memo models).1
  have present := standalone_valid_header_some_memo_parent_present (weights.length + 1) weights memo _ correct
  have hit := standalone_valid_header_some_memo_cache_hit (weights.length + 1) weights _ _ present
  change standaloneValidHeaderSomeMemoQuery (weights.length + 1) weights
    (standaloneValidHeaderSomeMemoQuery (weights.length + 1) weights memo).snd =
      standaloneValidHeaderSomeMemoQuery (weights.length + 1) weights memo
  rw [hit]
  exact Prod.ext correct.symm rfl

def standaloneValidHeaderSomeSourceRequests : List (List Nat) → StandaloneValidHeaderSomeMemo →
    List (Option Int) × StandaloneValidHeaderSomeMemo
  | [], memo => ([], memo)
  | word :: words, memo =>
    let first := standaloneValidHeaderSomeSourceQuery word memo
    let later := standaloneValidHeaderSomeSourceRequests words first.snd
    (first.fst :: later.fst, later.snd)

theorem standalone_valid_header_some_source_requests_models (words : List (List Nat))
    (domain : ∀ word ∈ words, 0 < word.length ∧ sortedMassList word = word)
    (memo : StandaloneValidHeaderSomeMemo) (models : StandaloneValidHeaderSomeMemoModels memo) :
    (standaloneValidHeaderSomeSourceRequests words memo).fst = words.map (fun word => some (listHeaderMass word : Int)) ∧
      StandaloneValidHeaderSomeMemoModels (standaloneValidHeaderSomeSourceRequests words memo).snd := by
  induction words generalizing memo with
  | nil => exact ⟨rfl, models⟩
  | cons word words ih =>
    have allowed := domain word (List.mem_cons_self)
    have first := standalone_valid_header_some_source_query_models word allowed.1 allowed.2 memo models
    have later := ih (fun key member => domain key (List.mem_cons_of_mem word member)) _ first.2
    constructor
    · change (standaloneValidHeaderSomeSourceQuery word memo).fst ::
        (standaloneValidHeaderSomeSourceRequests words _).fst = _
      rw [first.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_some_source_cold_requests (words : List (List Nat))
    (domain : ∀ word ∈ words, 0 < word.length ∧ sortedMassList word = word) :
    (standaloneValidHeaderSomeSourceRequests words []).fst = words.map (fun word => some (listHeaderMass word : Int)) ∧
      StandaloneValidHeaderSomeMemoModels (standaloneValidHeaderSomeSourceRequests words []).snd :=
  standalone_valid_header_some_source_requests_models words domain [] standalone_valid_header_some_memo_empty_models

theorem standalone_valid_header_some_source_cold_native (weights : List Nat)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights) :
    (standaloneValidHeaderSomeSourceQuery weights []).fst = some (compactHeaderMass weights : Int) := by
  rw [executable_header_mass_exact]
  exact (standalone_valid_header_some_source_cold_count weights nonempty ordered).1

theorem standalone_valid_header_some_memo_query_keep_keys (fuel : Nat) (weights : List Nat)
    (memo : StandaloneValidHeaderSomeMemo) (key : List Nat) (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderSomeMemoQuery fuel weights memo).snd.map Prod.fst := by
  induction fuel generalizing weights memo key with
  | zero => exact member
  | succ fuel ih =>
    cases found : memo.lookup weights with
    | some value => simp only [standaloneValidHeaderSomeMemoQuery, found]; exact member
    | none =>
      have kept := standalone_valid_header_some_memo_fresh_keep_keys (standaloneValidHeaderSomeMemoQuery fuel)
        weights (fun entry _ _ current wanted inside => ih entry.fst current wanted inside) memo key member
      rw [standaloneValidHeaderSomeMemoQuery, found]
      dsimp only
      cases result : (standaloneValidHeaderSomeMemoFresh (standaloneValidHeaderSomeMemoQuery fuel) weights memo).fst with
      | none => exact kept
      | some value => exact standalone_valid_header_some_memo_store_keeps_key _ weights key value kept

theorem standalone_valid_header_some_source_requests_keep_keys (words : List (List Nat))
    (memo : StandaloneValidHeaderSomeMemo) (key : List Nat) (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderSomeSourceRequests words memo).snd.map Prod.fst := by
  induction words generalizing memo with
  | nil => exact member
  | cons word words ih =>
    have first := standalone_valid_header_some_memo_query_keep_keys (word.length + 1) word memo key member
    exact ih _ first

theorem standalone_valid_header_some_source_requests_all_present (words : List (List Nat))
    (domain : ∀ word ∈ words, 0 < word.length ∧ sortedMassList word = word)
    (memo : StandaloneValidHeaderSomeMemo) (models : StandaloneValidHeaderSomeMemoModels memo)
    (key : List Nat) (member : key ∈ words) :
    key ∈ (standaloneValidHeaderSomeSourceRequests words memo).snd.map Prod.fst := by
  induction words generalizing memo with
  | nil => cases member
  | cons word words ih =>
    have allowed := domain word (List.mem_cons_self)
    have first := standalone_valid_header_some_source_query_models word allowed.1 allowed.2 memo models
    have tailDomain : ∀ next ∈ words, 0 < next.length ∧ sortedMassList next = next :=
      fun next inside => domain next (List.mem_cons_of_mem word inside)
    rcases List.mem_cons.mp member with same | later
    · subst key
      have present := standalone_valid_header_some_memo_parent_present (word.length + 1) word memo _ first.1
      have inside : word ∈ (standaloneValidHeaderSomeSourceQuery word memo).snd.map Prod.fst := by
        obtain ⟨before, after, equal, _⟩ := List.lookup_eq_some_iff.mp present
        apply List.mem_map.mpr
        refine ⟨(word, (listHeaderMass word : Int)), ?_, rfl⟩
        change (word, (listHeaderMass word : Int)) ∈ (standaloneValidHeaderSomeMemoQuery (word.length + 1) word memo).snd
        rw [equal]
        simp
      exact standalone_valid_header_some_source_requests_keep_keys words _ word inside
    · exact ih tailDomain _ first.2 later

theorem standalone_valid_header_some_source_history_lookup (words : List (List Nat))
    (domain : ∀ word ∈ words, 0 < word.length ∧ sortedMassList word = word)
    (memo : StandaloneValidHeaderSomeMemo) (models : StandaloneValidHeaderSomeMemoModels memo)
    (key : List Nat) (member : key ∈ words) :
    (standaloneValidHeaderSomeSourceRequests words memo).snd.lookup key = some (listHeaderMass key : Int) :=
  standalone_valid_header_some_memo_present_lookup _
    (standalone_valid_header_some_source_requests_models words domain memo models).2 key
    (standalone_valid_header_some_source_requests_all_present words domain memo models key member)

theorem standalone_valid_header_some_source_cold_history_lookup (words : List (List Nat))
    (domain : ∀ word ∈ words, 0 < word.length ∧ sortedMassList word = word)
    (key : List Nat) (member : key ∈ words) :
    (standaloneValidHeaderSomeSourceRequests words []).snd.lookup key = some (listHeaderMass key : Int) :=
  standalone_valid_header_some_source_history_lookup words domain [] standalone_valid_header_some_memo_empty_models key member

end ReducibleFlow.Formal

