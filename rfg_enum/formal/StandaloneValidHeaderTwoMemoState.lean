module
public import StandaloneValidHeaderTwoEvaluator

@[expose] public section

/-! Actual unbounded some-cache: literal (a,b,ordinary) keys and scalar integers.
Successful warm entries have positive ordered roots and sorted ordinary keys and the original graph
count; their model will be derived from arbitrary cold request histories. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderTwoKey := Nat × Nat × List Nat
abbrev StandaloneValidHeaderTwoMemo := List (StandaloneValidHeaderTwoKey × Int)

def StandaloneValidHeaderTwoMemoModels (memo : StandaloneValidHeaderTwoMemo) : Prop :=
  (memo.map Prod.fst).Nodup ∧ ∀ entry ∈ memo,
    0 < entry.fst.fst ∧ entry.fst.fst ≤ entry.fst.snd.fst ∧ sortedMassList entry.fst.snd.snd = entry.fst.snd.snd ∧ entry.snd = (listTwoHeaderMass entry.fst.fst entry.fst.snd.fst entry.fst.snd.snd : Int)

def standaloneValidHeaderTwoMemoStore (key : StandaloneValidHeaderTwoKey)
    (table : Int) (memo : StandaloneValidHeaderTwoMemo) :
    StandaloneValidHeaderTwoMemo :=
  (key, table) :: memo.filter (fun entry => entry.fst != key)

theorem standalone_valid_header_two_memo_empty_models : StandaloneValidHeaderTwoMemoModels [] :=
  ⟨List.nodup_nil, fun _ member => by cases member⟩

theorem standalone_valid_header_two_memo_lookup (memo : StandaloneValidHeaderTwoMemo)
    (models : StandaloneValidHeaderTwoMemoModels memo) (key : StandaloneValidHeaderTwoKey)
    (table : Int) (found : memo.lookup key = some table) :
    table = (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) := by
  obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp found
  exact (models.2 (key, table) (by rw [same]; simp)).2.2.2

theorem standalone_valid_header_two_memo_store_models (memo : StandaloneValidHeaderTwoMemo)
    (models : StandaloneValidHeaderTwoMemoModels memo) (key : StandaloneValidHeaderTwoKey)
    (table : Int)
    (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst)
    (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (correct : table = (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int)) :
    StandaloneValidHeaderTwoMemoModels (standaloneValidHeaderTwoMemoStore key table memo) := by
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
      exact ⟨positive, orderedRoots, ordered, correct⟩
    · exact models.2 entry (List.mem_filter.mp old).1

theorem standalone_valid_header_two_memo_store_getter (memo : StandaloneValidHeaderTwoMemo)
    (key : StandaloneValidHeaderTwoKey) (table : Int) :
    (standaloneValidHeaderTwoMemoStore key table memo).lookup key = some table :=
  List.lookup_cons_self

theorem standalone_valid_header_two_memo_store_keeps_key (memo : StandaloneValidHeaderTwoMemo)
    (stamp key : StandaloneValidHeaderTwoKey) (table : Int)
    (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderTwoMemoStore stamp table memo).map Prod.fst := by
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

theorem standalone_valid_header_two_memo_present_lookup (memo : StandaloneValidHeaderTwoMemo)
    (models : StandaloneValidHeaderTwoMemoModels memo) (key : StandaloneValidHeaderTwoKey)
    (member : key ∈ memo.map Prod.fst) : memo.lookup key = some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) := by
  cases found : memo.lookup key with
  | some value => exact congrArg some (standalone_valid_header_two_memo_lookup memo models key value found)
  | none =>
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp member
    have different := (List.lookup_eq_none_iff.mp found) entry inside
    rw [same] at different
    simp only [bne_self_eq_false] at different
    cases different

end ReducibleFlow.Formal

