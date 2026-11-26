module
public import OwnerRecursionModels
public import OwnerJointBounds

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem owner_stage_series_native (mass : Nat) (previous : NetworkPriorStages generatedNetworkAlgebra mass)
    (correct : ∀ smaller proof, NetworkNativeCorrect smaller (previous smaller proof))
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile = mass)
    (mode : Bool) (state : ElectionSPFiniteNetworkState) :
    ownerStageSeries generatedNetworkAlgebra mass previous profile same mode state =
      electionSPActualNumericSeriesGetter profile mode state.val := by
  have operands : (fun next smaller mode code =>
      (previous (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).gamma next rfl mode code) =
      (fun next _ mode code => electionSPActualNumericGammaGetter next mode code) := by
    funext next smaller mode code
    exact (correct (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).gamma next rfl mode code
  unfold ownerStageSeries
  rw [operands]
  exact owner_joint_guarded_physical profile mode state

theorem owner_stage_bounded_series_native (mass : Nat) (previous : NetworkPriorStages generatedNetworkAlgebra mass)
    (correct : ∀ smaller proof, NetworkNativeCorrect smaller (previous smaller proof))
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile = mass) :
    ownerStageBoundedSeries generatedNetworkAlgebra mass previous profile same =
      (fun next _ mode state => electionSPActualNumericSeriesGetter next mode state.val) := by
  funext next bounded mode state
  unfold ownerStageBoundedSeries
  split
  · rename_i equal
    exact owner_stage_series_native mass previous correct next equal mode state
  · exact (correct (numericCycleProfileWeight next) (by omega)).series next rfl mode state

theorem owner_stage_sets_native (mass : Nat) (previous : NetworkPriorStages generatedNetworkAlgebra mass)
    (correct : ∀ smaller proof, NetworkNativeCorrect smaller (previous smaller proof))
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile = mass)
    (mode : Bool) (state : ElectionSPFiniteNetworkState) :
    ownerStageSets generatedNetworkAlgebra mass previous profile same mode state =
      electionSPActualNumericSetGetter profile mode state := by
  have operands : (fun next smaller mode code =>
      (previous (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).sets next rfl mode code) =
      (fun next _ mode code => electionSPActualNumericSetGetter next mode code) := by
    funext next smaller mode code
    exact (correct (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).sets next rfl mode code
  unfold ownerStageSets
  rw [owner_stage_bounded_series_native mass previous correct profile same, operands]
  exact (generated_guarded_set_bridge profile _ _ mode state).trans
    (election_sp_strict_SET_ENTIRE_BOTH_pole_actual_count_guarded_operands profile mode state).symm

theorem owner_stage_gamma_native (mass : Nat) (previous : NetworkPriorStages generatedNetworkAlgebra mass)
    (correct : ∀ smaller proof, NetworkNativeCorrect smaller (previous smaller proof))
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile = mass)
    (mode : Bool) (state : ElectionSPFiniteNetworkState) :
    ownerStageGamma generatedNetworkAlgebra mass previous profile same mode state =
      electionSPActualNumericGammaGetter profile mode state := by
  have series : ownerStageSeries generatedNetworkAlgebra mass previous profile same mode =
      (fun code => electionSPActualNumericSeriesGetter profile mode code.val) := by
    funext code
    exact owner_stage_series_native mass previous correct profile same mode code
  have sets : ownerStageSets generatedNetworkAlgebra mass previous profile same mode = electionSPActualNumericSetGetter profile mode := by
    funext code
    exact owner_stage_sets_native mass previous correct profile same mode code
  unfold ownerStageGamma
  rw [series, sets]
  simpa only [same] using generated_gamma_cell_actual profile mode state

theorem owner_mass_step_native (mass : Nat) (previous : NetworkPriorStages generatedNetworkAlgebra mass)
    (correct : ∀ smaller proof, NetworkNativeCorrect smaller (previous smaller proof)) :
    NetworkNativeCorrect mass (ownerMassStep generatedNetworkAlgebra mass previous) :=
  ⟨owner_stage_series_native mass previous correct, owner_stage_sets_native mass previous correct,
    owner_stage_gamma_native mass previous correct⟩

theorem owner_recursive_stage_equation (machine : NetworkRecognizer) (mass : Nat) :
    ownerRecursiveStage machine mass = ownerMassStep machine mass (fun smaller _ => ownerRecursiveStage machine smaller) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf (ownerMassStep machine) mass

theorem owner_recursive_stage_native (mass : Nat) :
    NetworkNativeCorrect mass (ownerRecursiveStage generatedNetworkAlgebra mass) := by
  induction mass using Nat.strongRecOn with
  | ind mass previous =>
    rw [owner_recursive_stage_equation]
    exact owner_mass_step_native mass _ previous

theorem owner_recursive_stage_physical (mass : Nat) :
    NetworkMassCorrect generatedNetworkAlgebra mass (ownerRecursiveStage generatedNetworkAlgebra mass) := by
  have native := owner_recursive_stage_native mass
  constructor
  · intro profile same mode state
    exact (native.series profile same mode state).trans
      (generated_physical_series_bridge (numericCycleProfileVertexListing profile) _ mode state).symm
  · intro profile same mode state
    exact (native.sets profile same mode state).trans
      (generated_physical_set_bridge (numericCycleProfileVertexListing profile) _ mode state).symm
  · intro profile same mode state
    exact (native.gamma profile same mode state).trans
      ((election_sp_gamma_SET_ENTIRE_actual_Gamma_getter_IS_raw_native_count profile mode state).trans
        (generated_physical_gamma_bridge (numericCycleProfileVertexListing profile) _ mode state).symm)

theorem uniform_owner_network_counting_package : UniformOwnerNetworkCounting :=
  ⟨generatedNetworkAlgebra, generated_network_algebra_laws, generated_network_algebra_semantics,
    generated_network_physical_package, owner_recursive_stage_physical⟩

theorem owner_series_evaluator_native (profile : NumericCycleProfile) (mode : Bool) (state : ElectionSPFiniteNetworkState) :
    ownerSeriesEvaluator generatedNetworkAlgebra profile mode state = electionSPNumericSeriesEvaluator profile mode state.val :=
  ((owner_recursive_stage_native (numericCycleProfileWeight profile)).series profile rfl mode state).trans
    (election_sp_unfuelled_ENTIRE_BOTH_pole_S_evaluator_IS_actual_count profile mode state.val).symm

theorem owner_set_evaluator_native (profile : NumericCycleProfile) (mode : Bool) (state : ElectionSPFiniteNetworkState) :
    ownerSetEvaluator generatedNetworkAlgebra profile mode state = electionSPNumericSetEvaluator profile mode state :=
  ((owner_recursive_stage_native (numericCycleProfileWeight profile)).sets profile rfl mode state).trans
    (election_sp_unfuelled_ENTIRE_BOTH_pole_SET_evaluator_IS_actual_count profile mode state).symm

theorem owner_gamma_evaluator_native (profile : NumericCycleProfile) (mode : Bool) (state : ElectionSPFiniteNetworkState) :
    ownerGammaEvaluator generatedNetworkAlgebra profile mode state = electionSPNumericGammaEvaluator profile mode state :=
  ((owner_recursive_stage_native (numericCycleProfileWeight profile)).gamma profile rfl mode state).trans
    (election_sp_unfuelled_ENTIRE_BOTH_pole_Gamma_evaluator_IS_actual_count profile mode state).symm

#print axioms uniform_owner_network_counting_package
end ReducibleFlow.Statement
