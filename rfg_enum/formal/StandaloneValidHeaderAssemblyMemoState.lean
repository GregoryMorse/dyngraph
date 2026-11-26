module
public import StandaloneValidHeaderAssemblyRecursion
public import StandaloneValidHeaderBlockMemo

@[expose] public section

/-! Actual ordinary assembly OWN literal word cache and block-helper
cache are separate components. Entire signed mass-word tables stored. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderAssemblyKey := List Nat
abbrev StandaloneValidHeaderAssemblyMemo := List (StandaloneValidHeaderAssemblyKey × FiniteWeightedTable (List Nat))

def StandaloneValidHeaderAssemblyMemoModels (memo : StandaloneValidHeaderAssemblyMemo) : Prop :=
  (memo.map Prod.fst).Nodup ∧ ∀ entry ∈ memo,
    entry.snd = standaloneValidHeaderAssemblies entry.fst

def standaloneValidHeaderAssemblyMemoStore (key : StandaloneValidHeaderAssemblyKey)
    (table : FiniteWeightedTable (List Nat)) (memo : StandaloneValidHeaderAssemblyMemo) :
    StandaloneValidHeaderAssemblyMemo :=
  (key, table) :: memo.filter (fun entry => entry.fst != key)

theorem standalone_valid_header_assembly_memo_empty_models : StandaloneValidHeaderAssemblyMemoModels [] :=
  ⟨List.nodup_nil, fun _ member => by cases member⟩

theorem standalone_valid_header_assembly_memo_lookup (memo : StandaloneValidHeaderAssemblyMemo)
    (models : StandaloneValidHeaderAssemblyMemoModels memo) (key : StandaloneValidHeaderAssemblyKey)
    (table : FiniteWeightedTable (List Nat)) (found : memo.lookup key = some table) :
    table = standaloneValidHeaderAssemblies key := by
  obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp found
  exact models.2 (key, table) (by rw [same]; simp)

theorem standalone_valid_header_assembly_memo_store_models (memo : StandaloneValidHeaderAssemblyMemo)
    (models : StandaloneValidHeaderAssemblyMemoModels memo) (key : StandaloneValidHeaderAssemblyKey)
    (table : FiniteWeightedTable (List Nat))
    (correct : table = standaloneValidHeaderAssemblies key) :
    StandaloneValidHeaderAssemblyMemoModels (standaloneValidHeaderAssemblyMemoStore key table memo) := by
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

theorem standalone_valid_header_assembly_memo_store_getter (memo : StandaloneValidHeaderAssemblyMemo)
    (key : StandaloneValidHeaderAssemblyKey) (table : FiniteWeightedTable (List Nat)) :
    (standaloneValidHeaderAssemblyMemoStore key table memo).lookup key = some table :=
  List.lookup_cons_self

theorem standalone_valid_header_assembly_memo_store_keeps_key (memo : StandaloneValidHeaderAssemblyMemo)
    (stamp key : StandaloneValidHeaderAssemblyKey) (table : FiniteWeightedTable (List Nat))
    (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderAssemblyMemoStore stamp table memo).map Prod.fst := by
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

abbrev StandaloneValidHeaderAssemblyCaches := StandaloneValidHeaderAssemblyMemo × StandaloneValidHeaderBlockMemo

def StandaloneValidHeaderAssemblyCachesModels (caches : StandaloneValidHeaderAssemblyCaches) : Prop :=
  StandaloneValidHeaderAssemblyMemoModels caches.fst ∧ StandaloneValidHeaderLeafMemoModels standaloneValidHeaderBlockRow caches.snd

theorem standalone_valid_header_assembly_caches_empty_models : StandaloneValidHeaderAssemblyCachesModels ([], []) :=
  ⟨standalone_valid_header_assembly_memo_empty_models, standalone_valid_header_leaf_memo_empty_models standaloneValidHeaderBlockRow⟩

end ReducibleFlow.Formal

