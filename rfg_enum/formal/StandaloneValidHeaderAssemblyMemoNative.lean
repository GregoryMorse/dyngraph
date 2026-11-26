module
public import StandaloneValidHeaderAssemblyMemoPersistence

@[expose] public section

/-! Complete original assembly count and executable-native observations
of the ACTUAL coupled cached source, not just a scalar or finite prefix. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_assembly_source_whole_count (weights : List Nat)
    (caches : StandaloneValidHeaderAssemblyCaches) (models : StandaloneValidHeaderAssemblyCachesModels caches)
    (observe : List Nat → Int) :
    weightedTableObservation (standaloneValidHeaderAssemblySourceQuery weights caches).fst observe =
      listMassAssemblySum weights observe := by
  rw [(standalone_valid_header_assembly_source_query_models weights caches models).1]
  exact standalone_valid_header_assemblies_whole_count weights observe

theorem standalone_valid_header_assembly_source_whole_native (weights : List Nat)
    (caches : StandaloneValidHeaderAssemblyCaches) (models : StandaloneValidHeaderAssemblyCachesModels caches)
    (observe : List Nat → Int) :
    weightedTableObservation (standaloneValidHeaderAssemblySourceQuery weights caches).fst observe =
      weightedTableObservation (compactMassAssemblies weights) observe := by
  rw [(standalone_valid_header_assembly_source_query_models weights caches models).1]
  exact standalone_valid_header_assemblies_fuel_native weights.length weights observe

theorem standalone_valid_header_assembly_source_every_key (weights word : List Nat)
    (caches : StandaloneValidHeaderAssemblyCaches) (models : StandaloneValidHeaderAssemblyCachesModels caches) :
    standaloneCfgDictionaryRead (standaloneValidHeaderAssemblySourceQuery weights caches).fst word =
      listMassAssemblySum weights (fun state => if state = word then 1 else 0) := by
  rw [(standalone_valid_header_assembly_source_query_models weights caches models).1]
  exact standalone_valid_header_assemblies_actual_getter weights word

theorem standalone_valid_header_assembly_source_empty (caches : StandaloneValidHeaderAssemblyCaches)
    (models : StandaloneValidHeaderAssemblyCachesModels caches) :
    (standaloneValidHeaderAssemblySourceQuery [] caches).fst = [([], 1)] :=
  (standalone_valid_header_assembly_source_query_models [] caches models).1

theorem standalone_valid_header_assembly_source_cold_whole_count (weights : List Nat) (observe : List Nat → Int) :
    weightedTableObservation (standaloneValidHeaderAssemblySourceQuery weights ([], [])).fst observe =
      listMassAssemblySum weights observe :=
  standalone_valid_header_assembly_source_whole_count weights ([], []) standalone_valid_header_assembly_caches_empty_models observe

theorem standalone_valid_header_assembly_source_cold_whole_native (weights : List Nat) (observe : List Nat → Int) :
    weightedTableObservation (standaloneValidHeaderAssemblySourceQuery weights ([], [])).fst observe =
      weightedTableObservation (compactMassAssemblies weights) observe :=
  standalone_valid_header_assembly_source_whole_native weights ([], []) standalone_valid_header_assembly_caches_empty_models observe

end ReducibleFlow.Formal

