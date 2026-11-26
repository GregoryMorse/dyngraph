module
public import StandaloneValidHeaderSomeMemoEvaluator
public import StandaloneValidHeaderAssemblyMemoNative

@[expose] public section

/-! SAME accepted scalar own cache, now coupled to both actual ordinary
assembly/block caches. Warm validity will be derived from empty histories. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderSomeCoupledCaches := StandaloneValidHeaderSomeMemo × StandaloneValidHeaderAssemblyCaches

def StandaloneValidHeaderSomeCoupledModels (caches : StandaloneValidHeaderSomeCoupledCaches) : Prop :=
  StandaloneValidHeaderSomeMemoModels caches.fst ∧ StandaloneValidHeaderAssemblyCachesModels caches.snd

theorem standalone_valid_header_some_coupled_empty_models : StandaloneValidHeaderSomeCoupledModels ([], [], []) :=
  ⟨standalone_valid_header_some_memo_empty_models, standalone_valid_header_assembly_caches_empty_models⟩

end ReducibleFlow.Formal

