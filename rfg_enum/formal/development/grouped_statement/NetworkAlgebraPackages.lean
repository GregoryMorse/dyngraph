module
public import NetworkAlgebraModels
public import NetworkRecognitionPackages

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Restrict the effective native algebra to precisely its generated states.
No discarded raw MSO filler state is needed by the mathematical compiler. -/
abbrev generatedNetworkAlgebra : NetworkRecognizer where
  State := ElectionSPFiniteNetworkState
  states := electionSPEffectiveGeneratedStates.listing
  equality := electionSPEffectiveGeneratedStates.equality
  unit := electionSPFiniteUnit
  edge state := ⟨electionSPExecutableSeedState (some state), ⟨.edge state, rfl⟩⟩
  series := electionSPFiniteSeries
  parallel := electionSPFiniteParallel
  add := electionSPFinitePoleClosure
  exchange := electionSPFiniteExchange
  accept state := electionOriginalExecutableStateAccept state.val

theorem generated_network_evaluation (expression : ElectionSPNetworkExpression) :
    (generatedNetworkAlgebra.evaluate expression).val = electionSPExecutableNetworkState expression := by
  induction expression with
  | unit => rfl
  | edge state => rfl
  | series first second ih₁ ih₂ =>
    change electionOriginalExecutableGlueState true
      (generatedNetworkAlgebra.evaluate first).val (generatedNetworkAlgebra.evaluate second).val = _
    rw [ih₁, ih₂]; rfl
  | parallel first second ih₁ ih₂ =>
    change electionOriginalExecutableGlueState false
      (generatedNetworkAlgebra.evaluate first).val (generatedNetworkAlgebra.evaluate second).val = _
    rw [ih₁, ih₂]; rfl
  | add forward backward body ih =>
    change electionOriginalExecutablePoleClosureMap forward backward
      (generatedNetworkAlgebra.evaluate body).val = _
    rw [ih]; rfl
  | exchange body ih =>
    change electionOriginalExecutablePoleSwap (generatedNetworkAlgebra.evaluate body).val = _
    rw [ih]; rfl

theorem generated_network_algebra_laws : NetworkAlgebraLaws generatedNetworkAlgebra where
  reachable state := by
    obtain ⟨expression, same⟩ := state.property
    exact ⟨expression, Subtype.ext ((generated_network_evaluation expression).trans same)⟩
  parallel_comm := election_sp_states_ENTIRE_finite_parallel_comm
  parallel_assoc := election_sp_states_ENTIRE_finite_parallel_assoc
  parallel_unit_left := election_sp_states_ENTIRE_finite_parallel_unit_left
  parallel_unit_right := election_sp_states_ENTIRE_finite_parallel_unit_right
  series_assoc := election_sp_states_ENTIRE_finite_series_assoc
  exchange_involution := election_sp_states_ENTIRE_finite_exchange_involution
  exchange_parallel := election_sp_states_ENTIRE_finite_parallel_exchange
  exchange_series := election_sp_states_ENTIRE_finite_series_exchange

theorem generated_network_algebra_semantics : NetworkAlgebraSemantics generatedNetworkAlgebra := by
  have accept : ∀ expression, generatedNetworkAlgebra.accept
      (generatedNetworkAlgebra.evaluate expression) = true ↔
      ElectionOriginalProperBlockCondition (electionSPNetworkGraph expression) := by
    intro expression
    change electionOriginalExecutableStateAccept (generatedNetworkAlgebra.evaluate expression).val = true ↔ _
    rw [generated_network_evaluation]
    exact election_sp_states_ENTIRE_every_expression_original_acceptance expression
  refine ⟨accept, ?_⟩
  intro expression forward backward
  exact accept (.add forward backward expression)

theorem finite_counting_algebra_package : FiniteCountingAlgebra :=
  ⟨generatedNetworkAlgebra, generated_network_algebra_laws, generated_network_algebra_semantics⟩

theorem generated_series_word_bridge (word : List ElectionSPFiniteNetworkState) :
    Option.map Subtype.val (networkSeriesWord generatedNetworkAlgebra word) =
      electionSPNativeSeriesWord (word.map Subtype.val) := by
  cases word with
  | nil => rfl
  | cons first rest =>
    change some ((rest.foldl electionSPFiniteSeries first).val) =
      some ((rest.map Subtype.val).foldl (electionOriginalExecutableGlueState true) first.val)
    congr 1
    induction rest generalizing first with
    | nil => rfl
    | cons next tail ih => exact ih (electionSPFiniteSeries first next)

theorem network_parallel_permutation (machine : NetworkRecognizer)
    (laws : NetworkAlgebraLaws machine) (first second : List machine.State)
    (permutation : first.Perm second) :
    networkParallelWord machine first = networkParallelWord machine second := by
  induction permutation with
  | nil => rfl
  | cons head _ ih => exact congrArg (machine.parallel head) ih
  | swap a b tail =>
    change machine.parallel b (machine.parallel a _) = machine.parallel a (machine.parallel b _)
    rw [← laws.parallel_assoc, laws.parallel_comm b a, laws.parallel_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

#print axioms finite_counting_algebra_package
end ReducibleFlow.Statement
