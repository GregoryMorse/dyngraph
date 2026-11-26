module
public import StandaloneValidHeaderAssemblyMemoNative
public import StandaloneValidHeaderTwoAssemblies

@[expose] public section

/-! Actual NONRECURSIVE two-root assembler OWN raw(a,b,ordinary) cache.
Root-block and ordinary coupled caches remain distinct helper states. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderTwoAssemblyKey := Nat × Nat × List Nat
abbrev StandaloneValidHeaderTwoAssemblyMemo := List (StandaloneValidHeaderTwoAssemblyKey × FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey)

def standaloneValidHeaderTwoAssemblyTable (key : StandaloneValidHeaderTwoAssemblyKey) : FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey :=
  standaloneValidHeaderTwoAssemblies key.fst key.snd.fst key.snd.snd

def StandaloneValidHeaderTwoAssemblyMemoModels (memo : StandaloneValidHeaderTwoAssemblyMemo) : Prop :=
  (memo.map Prod.fst).Nodup ∧ ∀ entry ∈ memo,
    entry.snd = standaloneValidHeaderTwoAssemblyTable entry.fst

def standaloneValidHeaderTwoAssemblyMemoStore (key : StandaloneValidHeaderTwoAssemblyKey)
    (table : FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey) (memo : StandaloneValidHeaderTwoAssemblyMemo) :
    StandaloneValidHeaderTwoAssemblyMemo :=
  (key, table) :: memo.filter (fun entry => entry.fst != key)

theorem standalone_valid_header_two_assembly_memo_empty_models : StandaloneValidHeaderTwoAssemblyMemoModels [] :=
  ⟨List.nodup_nil, fun _ member => by cases member⟩

theorem standalone_valid_header_two_assembly_memo_lookup (memo : StandaloneValidHeaderTwoAssemblyMemo)
    (models : StandaloneValidHeaderTwoAssemblyMemoModels memo) (key : StandaloneValidHeaderTwoAssemblyKey)
    (table : FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey) (found : memo.lookup key = some table) :
    table = standaloneValidHeaderTwoAssemblyTable key := by
  obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp found
  exact models.2 (key, table) (by rw [same]; simp)

theorem standalone_valid_header_two_assembly_memo_store_models (memo : StandaloneValidHeaderTwoAssemblyMemo)
    (models : StandaloneValidHeaderTwoAssemblyMemoModels memo) (key : StandaloneValidHeaderTwoAssemblyKey)
    (table : FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey)
    (correct : table = standaloneValidHeaderTwoAssemblyTable key) :
    StandaloneValidHeaderTwoAssemblyMemoModels (standaloneValidHeaderTwoAssemblyMemoStore key table memo) := by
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

theorem standalone_valid_header_two_assembly_memo_store_getter (memo : StandaloneValidHeaderTwoAssemblyMemo)
    (key : StandaloneValidHeaderTwoAssemblyKey) (table : FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey) :
    (standaloneValidHeaderTwoAssemblyMemoStore key table memo).lookup key = some table :=
  List.lookup_cons_self

theorem standalone_valid_header_two_assembly_memo_store_keeps_key (memo : StandaloneValidHeaderTwoAssemblyMemo)
    (stamp key : StandaloneValidHeaderTwoAssemblyKey) (table : FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey)
    (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderTwoAssemblyMemoStore stamp table memo).map Prod.fst := by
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

abbrev StandaloneValidHeaderTwoAssemblyHelpers := StandaloneValidHeaderRootBlockMemo × StandaloneValidHeaderAssemblyCaches

def StandaloneValidHeaderTwoAssemblyHelpersModels (helpers : StandaloneValidHeaderTwoAssemblyHelpers) : Prop :=
  StandaloneValidHeaderLeafMemoModels (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd) helpers.fst ∧
    StandaloneValidHeaderAssemblyCachesModels helpers.snd

abbrev StandaloneValidHeaderTwoAssemblyCaches := StandaloneValidHeaderTwoAssemblyMemo × StandaloneValidHeaderTwoAssemblyHelpers

def StandaloneValidHeaderTwoAssemblyCachesModels (caches : StandaloneValidHeaderTwoAssemblyCaches) : Prop :=
  StandaloneValidHeaderTwoAssemblyMemoModels caches.fst ∧ StandaloneValidHeaderTwoAssemblyHelpersModels caches.snd

theorem standalone_valid_header_two_assembly_caches_empty_models : StandaloneValidHeaderTwoAssemblyCachesModels ([], [], [], []) :=
  ⟨standalone_valid_header_two_assembly_memo_empty_models,
    standalone_valid_header_leaf_memo_empty_models (fun key : Nat × List Nat => standaloneValidHeaderRootBlockRow key.fst key.snd),
    standalone_valid_header_assembly_caches_empty_models⟩

end ReducibleFlow.Formal

