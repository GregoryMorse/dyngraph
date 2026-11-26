module
public import StandaloneValidHeaderTwoMemoEvaluator
public import StandaloneValidHeaderTerminalMemoEvaluator
public import StandaloneValidHeaderTwoAssemblyMemoNative

@[expose] public section

/-! SAME accepted TWO scalar own memo, now coupled to the actual
terminal and twoassembler/rootblock/ordinary/block component caches. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderTwoCoupledCaches := StandaloneValidHeaderTwoMemo × StandaloneValidHeaderTerminalMemo × StandaloneValidHeaderTwoAssemblyCaches

def StandaloneValidHeaderTwoCoupledModels (caches : StandaloneValidHeaderTwoCoupledCaches) : Prop :=
  StandaloneValidHeaderTwoMemoModels caches.fst ∧ StandaloneValidHeaderTerminalMemoModels caches.snd.fst ∧
    StandaloneValidHeaderTwoAssemblyCachesModels caches.snd.snd

theorem standalone_valid_header_two_coupled_empty_models : StandaloneValidHeaderTwoCoupledModels ([], [], [], [], [], []) :=
  ⟨standalone_valid_header_two_memo_empty_models, standalone_valid_header_terminal_memo_empty_models,
    standalone_valid_header_two_assembly_caches_empty_models⟩

end ReducibleFlow.Formal

