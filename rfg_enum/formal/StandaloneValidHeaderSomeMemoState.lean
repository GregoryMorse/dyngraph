module
public import StandaloneValidHeaderSomeEvaluator

@[expose] public section

/-! Actual unbounded some-cache: literal mass-word keys and scalar integers.
Successful warm entries have sorted nonempty keys and the original graph
count; their model will be derived from arbitrary cold request histories. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderSomeKey := List Nat
abbrev StandaloneValidHeaderSomeMemo := List (StandaloneValidHeaderSomeKey × Int)

def StandaloneValidHeaderSomeMemoModels (memo : StandaloneValidHeaderSomeMemo) : Prop :=
  (memo.map Prod.fst).Nodup ∧ ∀ entry ∈ memo,
    0 < entry.fst.length ∧ sortedMassList entry.fst = entry.fst ∧ entry.snd = (listHeaderMass entry.fst : Int)

def standaloneValidHeaderSomeMemoStore (key : StandaloneValidHeaderSomeKey)
    (table : Int) (memo : StandaloneValidHeaderSomeMemo) :
    StandaloneValidHeaderSomeMemo :=
  (key, table) :: memo.filter (fun entry => entry.fst != key)

theorem standalone_valid_header_some_memo_empty_models : StandaloneValidHeaderSomeMemoModels [] :=
  ⟨List.nodup_nil, fun _ member => by cases member⟩

theorem standalone_valid_header_some_memo_lookup (memo : StandaloneValidHeaderSomeMemo)
    (models : StandaloneValidHeaderSomeMemoModels memo) (key : StandaloneValidHeaderSomeKey)
    (table : Int) (found : memo.lookup key = some table) :
    table = (listHeaderMass key : Int) := by
  obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp found
  exact (models.2 (key, table) (by rw [same]; simp)).2.2

theorem standalone_valid_header_some_memo_store_models (memo : StandaloneValidHeaderSomeMemo)
    (models : StandaloneValidHeaderSomeMemoModels memo) (key : StandaloneValidHeaderSomeKey)
    (table : Int)
    (nonempty : 0 < key.length) (ordered : sortedMassList key = key)
    (correct : table = (listHeaderMass key : Int)) :
    StandaloneValidHeaderSomeMemoModels (standaloneValidHeaderSomeMemoStore key table memo) := by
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
      exact ⟨nonempty, ordered, correct⟩
    · exact models.2 entry (List.mem_filter.mp old).1

theorem standalone_valid_header_some_memo_store_getter (memo : StandaloneValidHeaderSomeMemo)
    (key : StandaloneValidHeaderSomeKey) (table : Int) :
    (standaloneValidHeaderSomeMemoStore key table memo).lookup key = some table :=
  List.lookup_cons_self

theorem standalone_valid_header_some_memo_store_keeps_key (memo : StandaloneValidHeaderSomeMemo)
    (stamp key : StandaloneValidHeaderSomeKey) (table : Int)
    (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderSomeMemoStore stamp table memo).map Prod.fst := by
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

theorem standalone_valid_header_some_memo_present_lookup (memo : StandaloneValidHeaderSomeMemo)
    (models : StandaloneValidHeaderSomeMemoModels memo) (key : List Nat)
    (member : key ∈ memo.map Prod.fst) : memo.lookup key = some (listHeaderMass key : Int) := by
  cases found : memo.lookup key with
  | some value => exact congrArg some (standalone_valid_header_some_memo_lookup memo models key value found)
  | none =>
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp member
    have different := (List.lookup_eq_none_iff.mp found) entry inside
    rw [same] at different
    simp only [bne_self_eq_false] at different
    cases different

end ReducibleFlow.Formal

