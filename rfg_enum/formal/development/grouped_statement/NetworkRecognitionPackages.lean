module
public import NetworkRecognitionModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem support_package : SupportSpecification := by
  constructor
  · intro n E strong
    exact everywhere_biconnected_blocks_iff (finListing n).elements (finListing n).complete strong
  · intro n E strong everywhere
    exact everywhere_strong_no_k4_minor (finListing n).elements (finListing n).complete strong everywhere
  · intro n E strong everywhere S
    exact everywhere_induced_support_no_k4_minor (finListing n).elements (finListing n).complete strong everywhere S

/-- The previously proved effective MSO machine supplies a witness, without
placing its state encoding in the independent mathematical statement. -/
def effectiveNetworkRecognizer : NetworkRecognizer where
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

theorem effective_network_evaluation (expression : ElectionSPNetworkExpression) :
    effectiveNetworkRecognizer.evaluate expression = electionSPExecutableNetworkState expression := by
  induction expression with
  | unit => rfl
  | edge state => rfl
  | series first second ih₁ ih₂ =>
    change electionOriginalExecutableGlueState true
      (effectiveNetworkRecognizer.evaluate first) (effectiveNetworkRecognizer.evaluate second) = _
    rw [ih₁, ih₂]; rfl
  | parallel first second ih₁ ih₂ =>
    change electionOriginalExecutableGlueState false
      (effectiveNetworkRecognizer.evaluate first) (effectiveNetworkRecognizer.evaluate second) = _
    rw [ih₁, ih₂]; rfl
  | add forward backward body ih =>
    change electionOriginalExecutablePoleClosureMap forward backward
      (effectiveNetworkRecognizer.evaluate body) = _
    rw [ih]; rfl
  | exchange body ih =>
    change electionOriginalExecutablePoleSwap (effectiveNetworkRecognizer.evaluate body) = _
    rw [ih]; rfl

theorem network_recognition_package : NetworkRecognition := by
  refine ⟨effectiveNetworkRecognizer, ?_⟩
  intro expression
  rw [effective_network_evaluation]
  exact election_sp_states_ENTIRE_every_expression_original_acceptance expression

theorem support_recognition_package : SupportSpecification ∧ NetworkRecognition :=
  ⟨support_package, network_recognition_package⟩

#print axioms support_recognition_package
end ReducibleFlow.Statement
