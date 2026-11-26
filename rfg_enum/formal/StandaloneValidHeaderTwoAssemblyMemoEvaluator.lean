module
public import StandaloneValidHeaderTwoAssemblyMemoLoops

@[expose] public section

/-! Actual NONRECURSIVE own-cache hit/miss. A miss executes all concrete
coupled helper queries before storing the complete signed parent table. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderTwoAssemblySourceQuery (key : StandaloneValidHeaderTwoAssemblyKey)
    (caches : StandaloneValidHeaderTwoAssemblyCaches) :
    FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey × StandaloneValidHeaderTwoAssemblyCaches :=
  match caches.fst.lookup key with
  | some table => (table, caches)
  | none =>
    let fresh := standaloneValidHeaderTwoAssemblyMemoFresh key caches.snd
    (fresh.fst, (standaloneValidHeaderTwoAssemblyMemoStore key fresh.fst caches.fst, fresh.snd))

theorem standalone_valid_header_two_assembly_source_query_models (key : StandaloneValidHeaderTwoAssemblyKey)
    (caches : StandaloneValidHeaderTwoAssemblyCaches) (models : StandaloneValidHeaderTwoAssemblyCachesModels caches) :
    (standaloneValidHeaderTwoAssemblySourceQuery key caches).fst = standaloneValidHeaderTwoAssemblyTable key ∧
      StandaloneValidHeaderTwoAssemblyCachesModels (standaloneValidHeaderTwoAssemblySourceQuery key caches).snd := by
  cases found : caches.fst.lookup key with
  | some table =>
    simp only [standaloneValidHeaderTwoAssemblySourceQuery, found]
    exact ⟨standalone_valid_header_two_assembly_memo_lookup caches.fst models.1 key table found, models⟩
  | none =>
    have fresh := standalone_valid_header_two_assembly_memo_fresh_models key caches.snd models.2
    rw [standaloneValidHeaderTwoAssemblySourceQuery, found]
    exact ⟨fresh.1, standalone_valid_header_two_assembly_memo_store_models _ models.1 key _ fresh.1, fresh.2⟩

theorem standalone_valid_header_two_assembly_source_cold_entire (key : StandaloneValidHeaderTwoAssemblyKey) :
    (standaloneValidHeaderTwoAssemblySourceQuery key ([], [], [], [])).fst = standaloneValidHeaderTwoAssemblyTable key ∧
      StandaloneValidHeaderTwoAssemblyCachesModels (standaloneValidHeaderTwoAssemblySourceQuery key ([], [], [], [])).snd :=
  standalone_valid_header_two_assembly_source_query_models key ([], [], [], []) standalone_valid_header_two_assembly_caches_empty_models

theorem standalone_valid_header_two_assembly_source_cache_hit (key : StandaloneValidHeaderTwoAssemblyKey)
    (caches : StandaloneValidHeaderTwoAssemblyCaches) (table : FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey)
    (found : caches.fst.lookup key = some table) :
    standaloneValidHeaderTwoAssemblySourceQuery key caches = (table, caches) := by
  rw [standaloneValidHeaderTwoAssemblySourceQuery, found]

theorem standalone_valid_header_two_assembly_source_parent_present (key : StandaloneValidHeaderTwoAssemblyKey)
    (caches : StandaloneValidHeaderTwoAssemblyCaches) :
    (standaloneValidHeaderTwoAssemblySourceQuery key caches).snd.fst.lookup key =
      some (standaloneValidHeaderTwoAssemblySourceQuery key caches).fst := by
  cases found : caches.fst.lookup key with
  | some table => simp only [standaloneValidHeaderTwoAssemblySourceQuery, found]
  | none =>
    rw [standaloneValidHeaderTwoAssemblySourceQuery, found]
    exact standalone_valid_header_two_assembly_memo_store_getter _ key _

theorem standalone_valid_header_two_assembly_source_repeat (key : StandaloneValidHeaderTwoAssemblyKey)
    (caches : StandaloneValidHeaderTwoAssemblyCaches) :
    standaloneValidHeaderTwoAssemblySourceQuery key (standaloneValidHeaderTwoAssemblySourceQuery key caches).snd =
      standaloneValidHeaderTwoAssemblySourceQuery key caches := by
  rw [standalone_valid_header_two_assembly_source_cache_hit key _ _
    (standalone_valid_header_two_assembly_source_parent_present key caches)]

end ReducibleFlow.Formal

