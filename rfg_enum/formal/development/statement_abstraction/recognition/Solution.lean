module
public import DyngraphFormal

@[expose] public section
namespace ReducibleFlow.Publication
open ReducibleFlow.Formal

/-- A literal finite-state recognizer for two-pole network expressions.
The finite, duplicate-free state listing and decision procedure are data.
The expression evaluation below is structural recursion, not an oracle. -/
structure FiniteNetworkRecognizer where
  State : Type
  states : FiniteListing State
  equality : DecidableEq State
  unit : State
  edge : Fin 3 → State
  series : State → State → State
  parallel : State → State → State
  add : Bool → Bool → State → State
  exchange : State → State
  accept : State → Bool

def FiniteNetworkRecognizer.evaluate (machine : FiniteNetworkRecognizer) :
    ElectionSPNetworkExpression → machine.State
  | .unit => machine.unit
  | .edge state => machine.edge state
  | .series first second => machine.series (machine.evaluate first) (machine.evaluate second)
  | .parallel first second => machine.parallel (machine.evaluate first) (machine.evaluate second)
  | .add forward backward body => machine.add forward backward (machine.evaluate body)
  | .exchange body => machine.exchange (machine.evaluate body)

def concreteNetworkRecognizer : FiniteNetworkRecognizer where
  State := ElectionOriginalBlockFiniteState
  states := (electionMSOEffectiveType 2 8 8 8).listing
  equality := (electionMSOEffectiveType 2 8 8 8).equality
  unit := electionSPExecutableSeedState none
  edge state := electionSPExecutableSeedState (some state)
  series := electionOriginalExecutableGlueState true
  parallel := electionOriginalExecutableGlueState false
  add := electionOriginalExecutablePoleClosureMap
  exchange := electionOriginalExecutablePoleSwap
  accept := electionOriginalExecutableStateAccept

theorem concrete_network_recognizer_evaluation (expression : ElectionSPNetworkExpression) :
    concreteNetworkRecognizer.evaluate expression = electionSPExecutableNetworkState expression := by
  induction expression with
  | unit => rfl
  | edge state => rfl
  | series first second ih₁ ih₂ =>
      change electionOriginalExecutableGlueState true
        (concreteNetworkRecognizer.evaluate first) (concreteNetworkRecognizer.evaluate second) = _
      rw [ih₁, ih₂]
      rfl
  | parallel first second ih₁ ih₂ =>
      change electionOriginalExecutableGlueState false
        (concreteNetworkRecognizer.evaluate first) (concreteNetworkRecognizer.evaluate second) = _
      rw [ih₁, ih₂]
      rfl
  | add forward backward body ih =>
      change electionOriginalExecutablePoleClosureMap forward backward
        (concreteNetworkRecognizer.evaluate body) = _
      rw [ih]
      rfl
  | exchange body ih =>
      change electionOriginalExecutablePoleSwap (concreteNetworkRecognizer.evaluate body) = _
      rw [ih]
      rfl

/-- The accepted population is still the actual graph predicate, at every
expression size. This existence assertion exposes no particular MSO coding.
It is only the recognition component, not the cycle-index counting theorem. -/
theorem finite_network_recognizer_exists :
    ∃ machine : FiniteNetworkRecognizer,
      ∀ expression : ElectionSPNetworkExpression,
        machine.accept (machine.evaluate expression) = true ↔
          ElectionOriginalProperBlockCondition (electionSPNetworkGraph expression) := by
  refine ⟨concreteNetworkRecognizer, ?_⟩
  intro expression
  rw [concrete_network_recognizer_evaluation]
  exact election_sp_states_ENTIRE_every_expression_original_acceptance expression

#print axioms concrete_network_recognizer_evaluation
#print axioms finite_network_recognizer_exists
end ReducibleFlow.Publication

@[expose] public section
noncomputable section
set_option maxErrors 1000
namespace ReducibleFlow.Formal
section PublicationInitialUniverses
universe u w v
variable {V : Type u} {Q : Type v} {W : Type w}
open Classical
section PublicationFinalLayerDP
set_option autoImplicit false
universe p z q c d e f r s t
open Classical
theorem publication_final_network_interior_unit : ElectionSPNetworkInterior .unit = Fin 0 := by rfl

theorem publication_final_network_interior_edge (state : Fin 3) : ElectionSPNetworkInterior (.edge state) = Fin 0 := by rfl

theorem publication_final_network_interior_parallel (first second : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.parallel first second) = Sum
    (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second) := by rfl

theorem publication_final_network_interior_series (first second : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.series first second) = Sum (Fin 1) (Sum
    (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second)) := by rfl

theorem publication_final_network_interior_add (forward backward : Bool) (body : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.add forward backward body) =
    ElectionSPNetworkInterior body := by rfl

theorem publication_final_network_interior_exchange (body : ElectionSPNetworkExpression) : ElectionSPNetworkInterior (.exchange body) = ElectionSPNetworkInterior body := by rfl

theorem publication_final_network_graph_unit : electionSPNetworkGraph .unit = (fun first second => electionSPSeedBoolRelation none first second=true) := by rfl

theorem publication_final_network_graph_edge (state : Fin 3) : electionSPNetworkGraph (.edge state) = (fun first second => electionSPSeedBoolRelation (some state) first
    second=true) := by rfl

theorem publication_final_network_graph_parallel (first second : ElectionSPNetworkExpression) : electionSPNetworkGraph (.parallel first second) = electionMSOParallelUnion 2
    (electionSPNetworkGraph first) (electionSPNetworkGraph second) := by rfl

theorem publication_final_network_graph_series (first second : ElectionSPNetworkExpression) : electionSPNetworkGraph (.series first second) = transportedRelation
    (electionSPSeriesNormalization (ElectionSPNetworkInterior first) (ElectionSPNetworkInterior second)) (electionMSOSeriesUnion (electionSPNetworkGraph first)
    (electionSPNetworkGraph second)) := by rfl

theorem publication_final_network_graph_add (forward backward : Bool) (body : ElectionSPNetworkExpression) : electionSPNetworkGraph (.add forward backward body) =
    electionOriginalPoleClosure (electionSPNetworkGraph body) (.inl 0) (.inl 1) forward backward := by rfl

theorem publication_final_network_graph_exchange (body : ElectionSPNetworkExpression) : electionSPNetworkGraph (.exchange body) = transportedRelation (electionSPPoleSwapLabels
    (ElectionSPNetworkInterior body)) (electionSPNetworkGraph body) := by rfl

section
variable {L R : Type}
theorem publication_final_mso_left_pole (pole : Fin 2) : @electionMSOSeriesLeftEmbedding L R (.inl pole) = if pole.val=0 then .inl 0 else .inl 1 := by rfl

theorem publication_final_mso_left_value (value : L) : @electionMSOSeriesLeftEmbedding L R (.inr value) = .inr (.inl value) := by rfl

theorem publication_final_mso_right_pole (pole : Fin 2) : @electionMSOSeriesRightEmbedding L R (.inl pole) = if pole.val=0 then .inl 1 else .inl 2 := by rfl

theorem publication_final_mso_right_value (value : R) : @electionMSOSeriesRightEmbedding L R (.inr value) = .inr (.inr value) := by rfl

end
section
variable {A : Type}
theorem publication_final_pole_swap_pole (pole : Fin 2) : @electionSPPoleSwapCoordinate A (Sum.inl pole) = if pole.val=0 then Sum.inl 1 else Sum.inl 0 := by rfl

theorem publication_final_pole_swap_value (value : A) : electionSPPoleSwapCoordinate (Sum.inr value) = Sum.inr value := by rfl

end
theorem publication_final_series_normalization_pole_zero (L R : Type) : (electionSPSeriesNormalization L R).forward (Sum.inl 0) = Sum.inl 0 := by rfl

theorem publication_final_series_normalization_pole_one (L R : Type) : (electionSPSeriesNormalization L R).forward (Sum.inl 1) = Sum.inr (Sum.inl 0) := by rfl

theorem publication_final_series_normalization_pole_two (L R : Type) : (electionSPSeriesNormalization L R).forward (Sum.inl 2) = Sum.inl 1 := by rfl

theorem publication_final_series_normalization_left (L R : Type) (value : L) : (electionSPSeriesNormalization L R).forward (Sum.inr (Sum.inl value)) = Sum.inr (Sum.inr (Sum.inl
    value)) := by rfl

theorem publication_final_series_normalization_right (L R : Type) (value : R) : (electionSPSeriesNormalization L R).forward (Sum.inr (Sum.inr value)) = Sum.inr (Sum.inr (Sum.inr
    value)) := by rfl

end PublicationFinalLayerDP
end PublicationInitialUniverses
end ReducibleFlow.Formal
end
end
