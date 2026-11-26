module
public import StandaloneValidHeaderBlocks

@[expose] public section

/-! The actual nonrecursive block/root-block unbounded cache mechanism.
Literal input keys and entire signed source tables are stored; validity
is derived from empty for arbitrary finite request histories. -/
namespace ReducibleFlow.Formal

variable {K : Type} [BEq K] [LawfulBEq K]
abbrev StandaloneValidHeaderLeafMemo (K : Type) := List (K × FiniteWeightedTable Nat)

def StandaloneValidHeaderLeafMemoModels (produce : K → FiniteWeightedTable Nat) (memo : StandaloneValidHeaderLeafMemo K) : Prop :=
  (memo.map Prod.fst).Nodup ∧ ∀ entry ∈ memo,
    entry.snd = produce entry.fst

def standaloneValidHeaderLeafMemoStore (key : K)
    (table : FiniteWeightedTable Nat) (memo : StandaloneValidHeaderLeafMemo K) :
    StandaloneValidHeaderLeafMemo K :=
  (key, table) :: memo.filter (fun entry => entry.fst != key)

omit [BEq K] [LawfulBEq K] in
theorem standalone_valid_header_leaf_memo_empty_models (produce : K → FiniteWeightedTable Nat) :
    StandaloneValidHeaderLeafMemoModels produce [] :=
  ⟨List.nodup_nil, fun _ member => by cases member⟩

theorem standalone_valid_header_leaf_memo_lookup (produce : K → FiniteWeightedTable Nat) (memo : StandaloneValidHeaderLeafMemo K)
    (models : StandaloneValidHeaderLeafMemoModels produce memo) (key : K)
    (table : FiniteWeightedTable Nat) (found : memo.lookup key = some table) :
    table = produce key := by
  obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp found
  exact models.2 (key, table) (by rw [same]; simp)

theorem standalone_valid_header_leaf_memo_store_models (produce : K → FiniteWeightedTable Nat) (memo : StandaloneValidHeaderLeafMemo K)
    (models : StandaloneValidHeaderLeafMemoModels produce memo) (key : K)
    (table : FiniteWeightedTable Nat)
    (correct : table = produce key) :
    StandaloneValidHeaderLeafMemoModels produce (standaloneValidHeaderLeafMemoStore key table memo) := by
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨entry, filtered, same⟩ := List.mem_map.mp member
      have different := (List.mem_filter.mp filtered).2
      simp only [same, bne_self_eq_false] at different
      cases different
    · exact List.Nodup.sublist (List.filter_sublist.map Prod.fst) models.1
  · intro entry member
    rcases List.mem_cons.mp member with same | old
    · subst entry
      exact correct
    · exact models.2 entry (List.mem_filter.mp old).1

theorem standalone_valid_header_leaf_memo_store_getter (memo : StandaloneValidHeaderLeafMemo K)
    (key : K) (table : FiniteWeightedTable Nat) :
    (standaloneValidHeaderLeafMemoStore key table memo).lookup key = some table :=
  List.lookup_cons_self

theorem standalone_valid_header_leaf_memo_store_keeps_key (memo : StandaloneValidHeaderLeafMemo K)
    (stamp key : K) (table : FiniteWeightedTable Nat)
    (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderLeafMemoStore stamp table memo).map Prod.fst := by
  classical
  obtain ⟨entry, old, same⟩ := List.mem_map.mp member
  by_cases equal : key = stamp
  · rw [equal]
    change stamp ∈ stamp :: _
    exact List.mem_cons_self
  · apply List.mem_cons.mpr
    right
    apply List.mem_map.mpr
    refine ⟨entry, List.mem_filter.mpr ⟨old, ?_⟩, same⟩
    simp only [same, bne_iff_ne]
    exact equal

def standaloneValidHeaderLeafQuery (produce : K → FiniteWeightedTable Nat) (key : K)
    (memo : StandaloneValidHeaderLeafMemo K) : FiniteWeightedTable Nat × StandaloneValidHeaderLeafMemo K :=
  match memo.lookup key with
  | some table => (table, memo)
  | none =>
    let table := produce key
    (table, standaloneValidHeaderLeafMemoStore key table memo)

theorem standalone_valid_header_leaf_query_models (produce : K → FiniteWeightedTable Nat) (key : K)
    (memo : StandaloneValidHeaderLeafMemo K) (models : StandaloneValidHeaderLeafMemoModels produce memo) :
    (standaloneValidHeaderLeafQuery produce key memo).fst = produce key ∧
      StandaloneValidHeaderLeafMemoModels produce (standaloneValidHeaderLeafQuery produce key memo).snd := by
  cases found : memo.lookup key with
  | some table =>
    simp only [standaloneValidHeaderLeafQuery, found]
    exact ⟨standalone_valid_header_leaf_memo_lookup produce memo models key table found, models⟩
  | none =>
    rw [standaloneValidHeaderLeafQuery, found]
    exact ⟨rfl, standalone_valid_header_leaf_memo_store_models produce memo models key _ rfl⟩

omit [LawfulBEq K] in
theorem standalone_valid_header_leaf_query_hit (produce : K → FiniteWeightedTable Nat) (key : K)
    (memo : StandaloneValidHeaderLeafMemo K) (table : FiniteWeightedTable Nat) (found : memo.lookup key = some table) :
    standaloneValidHeaderLeafQuery produce key memo = (table, memo) := by
  rw [standaloneValidHeaderLeafQuery, found]

theorem standalone_valid_header_leaf_query_parent (produce : K → FiniteWeightedTable Nat) (key : K)
    (memo : StandaloneValidHeaderLeafMemo K) :
    (standaloneValidHeaderLeafQuery produce key memo).snd.lookup key =
      some (standaloneValidHeaderLeafQuery produce key memo).fst := by
  cases found : memo.lookup key with
  | some table => simp only [standaloneValidHeaderLeafQuery, found]
  | none =>
    rw [standaloneValidHeaderLeafQuery, found]
    exact standalone_valid_header_leaf_memo_store_getter _ key _

theorem standalone_valid_header_leaf_query_repeat (produce : K → FiniteWeightedTable Nat) (key : K)
    (memo : StandaloneValidHeaderLeafMemo K) :
    standaloneValidHeaderLeafQuery produce key (standaloneValidHeaderLeafQuery produce key memo).snd =
      standaloneValidHeaderLeafQuery produce key memo :=
  (standalone_valid_header_leaf_query_hit produce key _ _
    (standalone_valid_header_leaf_query_parent produce key memo)).trans (Prod.eta _)

theorem standalone_valid_header_leaf_query_keep_keys (produce : K → FiniteWeightedTable Nat) (key wanted : K)
    (memo : StandaloneValidHeaderLeafMemo K) (member : wanted ∈ memo.map Prod.fst) :
    wanted ∈ (standaloneValidHeaderLeafQuery produce key memo).snd.map Prod.fst := by
  cases found : memo.lookup key with
  | some table => simp only [standaloneValidHeaderLeafQuery, found]; exact member
  | none =>
    rw [standaloneValidHeaderLeafQuery, found]
    exact standalone_valid_header_leaf_memo_store_keeps_key memo key wanted _ member

def standaloneValidHeaderLeafRequests (produce : K → FiniteWeightedTable Nat) : List K →
    StandaloneValidHeaderLeafMemo K → List (FiniteWeightedTable Nat) × StandaloneValidHeaderLeafMemo K
  | [], memo => ([], memo)
  | key :: keys, memo =>
    let first := standaloneValidHeaderLeafQuery produce key memo
    let later := standaloneValidHeaderLeafRequests produce keys first.snd
    (first.fst :: later.fst, later.snd)

theorem standalone_valid_header_leaf_requests_models (produce : K → FiniteWeightedTable Nat) (keys : List K)
    (memo : StandaloneValidHeaderLeafMemo K) (models : StandaloneValidHeaderLeafMemoModels produce memo) :
    (standaloneValidHeaderLeafRequests produce keys memo).fst = keys.map produce ∧
      StandaloneValidHeaderLeafMemoModels produce (standaloneValidHeaderLeafRequests produce keys memo).snd := by
  induction keys generalizing memo with
  | nil => exact ⟨rfl, models⟩
  | cons key keys ih =>
    have first := standalone_valid_header_leaf_query_models produce key memo models
    have later := ih _ first.2
    constructor
    · change (standaloneValidHeaderLeafQuery produce key memo).fst ::
        (standaloneValidHeaderLeafRequests produce keys _).fst = _
      rw [first.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_leaf_cold_requests (produce : K → FiniteWeightedTable Nat) (keys : List K) :
    (standaloneValidHeaderLeafRequests produce keys []).fst = keys.map produce ∧
      StandaloneValidHeaderLeafMemoModels produce (standaloneValidHeaderLeafRequests produce keys []).snd :=
  standalone_valid_header_leaf_requests_models produce keys [] (standalone_valid_header_leaf_memo_empty_models produce)

theorem standalone_valid_header_leaf_requests_keep_keys (produce : K → FiniteWeightedTable Nat) (keys : List K)
    (memo : StandaloneValidHeaderLeafMemo K) (wanted : K) (member : wanted ∈ memo.map Prod.fst) :
    wanted ∈ (standaloneValidHeaderLeafRequests produce keys memo).snd.map Prod.fst := by
  induction keys generalizing memo with
  | nil => exact member
  | cons key keys ih => exact ih _ (standalone_valid_header_leaf_query_keep_keys produce key wanted memo member)

theorem standalone_valid_header_leaf_requests_all_present (produce : K → FiniteWeightedTable Nat) (keys : List K)
    (memo : StandaloneValidHeaderLeafMemo K) (wanted : K) (member : wanted ∈ keys) :
    wanted ∈ (standaloneValidHeaderLeafRequests produce keys memo).snd.map Prod.fst := by
  induction keys generalizing memo with
  | nil => cases member
  | cons key keys ih =>
    rcases List.mem_cons.mp member with same | later
    · subst wanted
      have present := standalone_valid_header_leaf_query_parent produce key memo
      have inside : key ∈ (standaloneValidHeaderLeafQuery produce key memo).snd.map Prod.fst := by
        obtain ⟨before, after, equal, _⟩ := List.lookup_eq_some_iff.mp present
        apply List.mem_map.mpr
        refine ⟨(key, (standaloneValidHeaderLeafQuery produce key memo).fst), ?_, rfl⟩
        rw [equal]
        simp
      exact standalone_valid_header_leaf_requests_keep_keys produce keys _ key inside
    · exact ih _ later

theorem standalone_valid_header_leaf_history_lookup (produce : K → FiniteWeightedTable Nat) (keys : List K)
    (memo : StandaloneValidHeaderLeafMemo K) (models : StandaloneValidHeaderLeafMemoModels produce memo)
    (key : K) (member : key ∈ keys) :
    (standaloneValidHeaderLeafRequests produce keys memo).snd.lookup key = some (produce key) := by
  have valid := (standalone_valid_header_leaf_requests_models produce keys memo models).2
  have present := standalone_valid_header_leaf_requests_all_present produce keys memo key member
  cases found : (standaloneValidHeaderLeafRequests produce keys memo).snd.lookup key with
  | some table => exact congrArg some (standalone_valid_header_leaf_memo_lookup produce _ valid key table found)
  | none =>
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp present
    have different := (List.lookup_eq_none_iff.mp found) entry inside
    rw [same] at different
    simp only [bne_self_eq_false] at different
    cases different

end ReducibleFlow.Formal

