module
public import StandaloneValidHeaderTwoAssemblyMemoPersistence

@[expose] public section

/-! Full original protected-partition counts and named native evaluator
interfaces, including the literal min/max OUTPUT key and default queries.
Parent cache keys retain the original a,b,ordinary roles without sorting. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_two_assembly_source_whole_count (key : StandaloneValidHeaderTwoAssemblyKey)
    (caches : StandaloneValidHeaderTwoAssemblyCaches) (models : StandaloneValidHeaderTwoAssemblyCachesModels caches)
    (observe : StandaloneValidHeaderTwoAssemblyKey → Int) :
    weightedTableObservation (standaloneValidHeaderTwoAssemblySourceQuery key caches).fst observe =
      listTwoProtectedMassAssemblySum key.fst key.snd.fst key.snd.snd
        (fun first second ordinary => observe (min first second, max first second, ordinary)) := by
  rw [(standalone_valid_header_two_assembly_source_query_models key caches models).1]
  exact standalone_valid_header_two_assemblies_whole_count key.fst key.snd.fst key.snd.snd observe

theorem standalone_valid_header_two_assembly_source_whole_native (key : StandaloneValidHeaderTwoAssemblyKey)
    (caches : StandaloneValidHeaderTwoAssemblyCaches) (models : StandaloneValidHeaderTwoAssemblyCachesModels caches)
    (observe : StandaloneValidHeaderTwoAssemblyKey → Int) :
    weightedTableObservation (standaloneValidHeaderTwoAssemblySourceQuery key caches).fst observe =
      weightedTableObservation (compactTwoProtectedMassAssemblies key.fst key.snd.fst key.snd.snd)
        (fun state => observe (min state.fst state.snd.fst, max state.fst state.snd.fst, state.snd.snd)) := by
  rw [standalone_valid_header_two_assembly_source_whole_count key caches models]
  exact (executable_two_protected_mass_assemblies_exact key.fst key.snd.fst key.snd.snd
    (fun first second ordinary => observe (min first second, max first second, ordinary))).symm

theorem standalone_valid_header_two_assembly_source_every_key (key output : StandaloneValidHeaderTwoAssemblyKey)
    (caches : StandaloneValidHeaderTwoAssemblyCaches) (models : StandaloneValidHeaderTwoAssemblyCachesModels caches) :
    standaloneCfgDictionaryRead (standaloneValidHeaderTwoAssemblySourceQuery key caches).fst output =
      listTwoProtectedMassAssemblySum key.fst key.snd.fst key.snd.snd (fun first second ordinary =>
        if (min first second, max first second, ordinary) = output then 1 else 0) := by
  rw [(standalone_valid_header_two_assembly_source_query_models key caches models).1]
  exact standalone_valid_header_two_assemblies_actual_getter key.fst key.snd.fst key.snd.snd output

theorem standalone_valid_header_two_assembly_source_every_native_key (key output : StandaloneValidHeaderTwoAssemblyKey)
    (caches : StandaloneValidHeaderTwoAssemblyCaches) (models : StandaloneValidHeaderTwoAssemblyCachesModels caches) :
    standaloneCfgDictionaryRead (standaloneValidHeaderTwoAssemblySourceQuery key caches).fst output =
      weightedTableObservation (compactTwoProtectedMassAssemblies key.fst key.snd.fst key.snd.snd) (fun state =>
        if (min state.fst state.snd.fst, max state.fst state.snd.fst, state.snd.snd) = output then 1 else 0) := by
  rw [standalone_valid_header_two_assembly_source_every_key key output caches models]
  exact (executable_two_protected_mass_assemblies_exact key.fst key.snd.fst key.snd.snd
    (fun first second ordinary => if (min first second, max first second, ordinary) = output then 1 else 0)).symm

theorem standalone_valid_header_two_assembly_source_cold_whole_native (key : StandaloneValidHeaderTwoAssemblyKey)
    (observe : StandaloneValidHeaderTwoAssemblyKey → Int) :
    weightedTableObservation (standaloneValidHeaderTwoAssemblySourceQuery key ([], [], [], [])).fst observe =
      weightedTableObservation (compactTwoProtectedMassAssemblies key.fst key.snd.fst key.snd.snd)
        (fun state => observe (min state.fst state.snd.fst, max state.fst state.snd.fst, state.snd.snd)) :=
  standalone_valid_header_two_assembly_source_whole_native key ([], [], [], []) standalone_valid_header_two_assembly_caches_empty_models observe

theorem standalone_valid_header_two_assembly_source_empty (a b : Nat) :
    (standaloneValidHeaderTwoAssemblySourceQuery (a, b, []) ([], [], [], [])).fst = [((min a b, max a b, []), 1)] := by
  rw [(standalone_valid_header_two_assembly_source_cold_entire (a, b, [])).1]
  have pairs : standaloneValidHeaderSubsetPairs [] = [([], [], 1)] := by
    simp [standaloneValidHeaderSubsetPairs, standalone_valid_header_subs_empty, standaloneValidHeaderSubtract,
      sortedMassValues, uniqueMassValues, sortedMassList]
  simp [standaloneValidHeaderTwoAssemblyTable, standaloneValidHeaderTwoAssemblies, standaloneValidHeaderTwoAssemblyEntries,
    pairs, standalone_valid_header_root_block_empty, standalone_valid_header_assemblies_empty,
    standaloneValidHeaderCounterFinish, standaloneValidHeaderCounterLoop, standaloneCfgDictionaryRead, standaloneCfgDictionaryWrite]

end ReducibleFlow.Formal

