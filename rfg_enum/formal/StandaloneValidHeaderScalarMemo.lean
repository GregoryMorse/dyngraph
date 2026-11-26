module
public import RobinsonStrongNative
public import StandaloneLabeledCfgOperators

@[expose] public section

/-! Literal unbounded scalar caches used by _itilda/_lam/_strong_labeled.
The model describes entries; actual misses must compute and prove them. -/
namespace ReducibleFlow.Formal

universe u
abbrev StandaloneValidHeaderScalarMemo (K : Type u) := List (K × Int)

def StandaloneValidHeaderScalarModels {K : Type u} (value : K → Int)
    (memo : StandaloneValidHeaderScalarMemo K) : Prop :=
  (memo.map Prod.fst).Nodup ∧ ∀ entry ∈ memo, entry.snd = value entry.fst

def standaloneValidHeaderScalarStore {K : Type u} [BEq K] (key : K) (value : Int)
    (memo : StandaloneValidHeaderScalarMemo K) : StandaloneValidHeaderScalarMemo K :=
  (key, value) :: memo.filter (fun entry => entry.fst != key)

theorem standalone_valid_header_scalar_empty_models {K : Type u} (value : K → Int) :
    StandaloneValidHeaderScalarModels value [] := ⟨List.nodup_nil, fun _ member => by cases member⟩

theorem standalone_valid_header_scalar_lookup {K : Type u} [BEq K] [LawfulBEq K]
    (value : K → Int) (memo : StandaloneValidHeaderScalarMemo K)
    (models : StandaloneValidHeaderScalarModels value memo) (key : K) (result : Int)
    (found : memo.lookup key = some result) : result = value key := by
  obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp found
  exact models.2 (key, result) (by rw [same]; simp)

theorem standalone_valid_header_scalar_store_models {K : Type u} [BEq K] [LawfulBEq K]
    (value : K → Int) (memo : StandaloneValidHeaderScalarMemo K)
    (models : StandaloneValidHeaderScalarModels value memo) (key : K) (result : Int)
    (correct : result = value key) :
    StandaloneValidHeaderScalarModels value (standaloneValidHeaderScalarStore key result memo) := by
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
    · subst entry; exact correct
    · exact models.2 entry (List.mem_filter.mp old).1

theorem standalone_valid_header_scalar_store_getter {K : Type u} [BEq K] [LawfulBEq K]
    (memo : StandaloneValidHeaderScalarMemo K) (key : K) (value : Int) :
    (standaloneValidHeaderScalarStore key value memo).lookup key = some value := List.lookup_cons_self

theorem standalone_valid_header_scalar_store_keeps_key {K : Type u} [BEq K] [LawfulBEq K]
    (memo : StandaloneValidHeaderScalarMemo K) (stamp key : K) (value : Int)
    (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderScalarStore stamp value memo).map Prod.fst := by
  obtain ⟨entry, old, same⟩ := List.mem_map.mp member
  by_cases equal : key = stamp
  · rw [equal]; change stamp ∈ stamp :: _; exact List.mem_cons_self
  · apply List.mem_cons.mpr; right
    apply List.mem_map.mpr
    refine ⟨entry, List.mem_filter.mpr ⟨old, ?_⟩, same⟩
    simp only [same, bne_iff_ne]
    exact equal

def StandaloneValidHeaderScalarRetains {K : Type u}
    (before after : StandaloneValidHeaderScalarMemo K) : Prop :=
  ∀ key ∈ before.map Prod.fst, key ∈ after.map Prod.fst

theorem standalone_valid_header_scalar_retains_refl {K : Type u} (memo : StandaloneValidHeaderScalarMemo K) :
    StandaloneValidHeaderScalarRetains memo memo := fun _ member => member

theorem standalone_valid_header_scalar_retains_trans {K : Type u}
    (before middle after : StandaloneValidHeaderScalarMemo K)
    (first : StandaloneValidHeaderScalarRetains before middle) (later : StandaloneValidHeaderScalarRetains middle after) :
    StandaloneValidHeaderScalarRetains before after := fun key member => later key (first key member)

end ReducibleFlow.Formal

