module
public import NetworkRecursionModels
public import NetworkSetPackages
public import NetworkPhysicalPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

structure NetworkNativeCorrect (mass : Nat) (stage : NetworkMassStage generatedNetworkAlgebra mass) : Prop where
  series : ∀ profile same mode state, stage.series profile same mode state =
    electionSPActualNumericSeriesGetter profile mode state.val
  sets : ∀ profile same mode state, stage.sets profile same mode state =
    electionSPActualNumericSetGetter profile mode state
  gamma : ∀ profile same mode state, stage.gamma profile same mode state =
    electionSPActualNumericGammaGetter profile mode state

theorem network_stage_series_native (mass : Nat) (previous : NetworkPriorStages generatedNetworkAlgebra mass)
    (correct : ∀ smaller proof, NetworkNativeCorrect smaller (previous smaller proof))
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile = mass)
    (mode : Bool) (state : ElectionSPFiniteNetworkState) :
    networkStageSeries generatedNetworkAlgebra mass previous profile same mode state =
      electionSPActualNumericSeriesGetter profile mode state.val := by
  have operands : (fun next smaller mode code =>
      (previous (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).gamma next rfl mode code) =
      (fun next _ mode code => electionSPActualNumericGammaGetter next mode code) := by
    funext next smaller mode code
    exact (correct (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).gamma next rfl mode code
  unfold networkStageSeries
  rw [operands]
  exact (generated_guarded_series_bridge profile _ mode state).trans
    (election_sp_strict_S_ENTIRE_BOTH_pole_actual_count_guarded_smaller_Gamma profile mode state.val).symm

theorem network_stage_bounded_series_native (mass : Nat) (previous : NetworkPriorStages generatedNetworkAlgebra mass)
    (correct : ∀ smaller proof, NetworkNativeCorrect smaller (previous smaller proof))
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile = mass) :
    networkStageBoundedSeries generatedNetworkAlgebra mass previous profile same =
      (fun next _ mode state => electionSPActualNumericSeriesGetter next mode state.val) := by
  funext next bounded mode state
  unfold networkStageBoundedSeries
  split
  · rename_i equal
    exact network_stage_series_native mass previous correct next equal mode state
  · exact (correct (numericCycleProfileWeight next) (by omega)).series next rfl mode state

theorem network_stage_sets_native (mass : Nat) (previous : NetworkPriorStages generatedNetworkAlgebra mass)
    (correct : ∀ smaller proof, NetworkNativeCorrect smaller (previous smaller proof))
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile = mass)
    (mode : Bool) (state : ElectionSPFiniteNetworkState) :
    networkStageSets generatedNetworkAlgebra mass previous profile same mode state =
      electionSPActualNumericSetGetter profile mode state := by
  have operands : (fun next smaller mode code =>
      (previous (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).sets next rfl mode code) =
      (fun next _ mode code => electionSPActualNumericSetGetter next mode code) := by
    funext next smaller mode code
    exact (correct (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).sets next rfl mode code
  unfold networkStageSets
  rw [network_stage_bounded_series_native mass previous correct profile same, operands]
  exact (generated_guarded_set_bridge profile _ _ mode state).trans
    (election_sp_strict_SET_ENTIRE_BOTH_pole_actual_count_guarded_operands profile mode state).symm

theorem network_stage_gamma_native (mass : Nat) (previous : NetworkPriorStages generatedNetworkAlgebra mass)
    (correct : ∀ smaller proof, NetworkNativeCorrect smaller (previous smaller proof))
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile = mass)
    (mode : Bool) (state : ElectionSPFiniteNetworkState) :
    networkStageGamma generatedNetworkAlgebra mass previous profile same mode state =
      electionSPActualNumericGammaGetter profile mode state := by
  have series : networkStageSeries generatedNetworkAlgebra mass previous profile same mode =
      (fun code => electionSPActualNumericSeriesGetter profile mode code.val) := by
    funext code
    exact network_stage_series_native mass previous correct profile same mode code
  have sets : networkStageSets generatedNetworkAlgebra mass previous profile same mode =
      electionSPActualNumericSetGetter profile mode := by
    funext code
    exact network_stage_sets_native mass previous correct profile same mode code
  unfold networkStageGamma
  rw [series, sets]
  simpa only [same] using generated_gamma_cell_actual profile mode state

theorem network_mass_step_native (mass : Nat) (previous : NetworkPriorStages generatedNetworkAlgebra mass)
    (correct : ∀ smaller proof, NetworkNativeCorrect smaller (previous smaller proof)) :
    NetworkNativeCorrect mass (networkMassStep generatedNetworkAlgebra mass previous) :=
  ⟨network_stage_series_native mass previous correct,
    network_stage_sets_native mass previous correct,
    network_stage_gamma_native mass previous correct⟩

theorem network_recursive_stage_equation (machine : NetworkRecognizer) (mass : Nat) :
    networkRecursiveStage machine mass = networkMassStep machine mass
      (fun smaller _ => networkRecursiveStage machine smaller) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf (networkMassStep machine) mass

theorem network_recursive_stage_native (mass : Nat) :
    NetworkNativeCorrect mass (networkRecursiveStage generatedNetworkAlgebra mass) := by
  induction mass using Nat.strongRecOn with
  | ind mass previous =>
    rw [network_recursive_stage_equation]
    exact network_mass_step_native mass _ previous

theorem network_recursive_stage_physical (mass : Nat) :
    NetworkMassCorrect generatedNetworkAlgebra mass (networkRecursiveStage generatedNetworkAlgebra mass) := by
  have native := network_recursive_stage_native mass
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

theorem uniform_finite_network_counting_package : UniformFiniteNetworkCounting :=
  ⟨generatedNetworkAlgebra, generated_network_algebra_laws, generated_network_algebra_semantics,
    generated_network_physical_package, network_recursive_stage_physical⟩

theorem network_series_evaluator_native (profile : NumericCycleProfile) (mode : Bool)
    (state : ElectionSPFiniteNetworkState) :
    networkSeriesEvaluator generatedNetworkAlgebra profile mode state =
      electionSPNumericSeriesEvaluator profile mode state.val :=
  ((network_recursive_stage_native (numericCycleProfileWeight profile)).series profile rfl mode state).trans
    (election_sp_unfuelled_ENTIRE_BOTH_pole_S_evaluator_IS_actual_count profile mode state.val).symm

theorem network_set_evaluator_native (profile : NumericCycleProfile) (mode : Bool)
    (state : ElectionSPFiniteNetworkState) :
    networkSetEvaluator generatedNetworkAlgebra profile mode state =
      electionSPNumericSetEvaluator profile mode state :=
  ((network_recursive_stage_native (numericCycleProfileWeight profile)).sets profile rfl mode state).trans
    (election_sp_unfuelled_ENTIRE_BOTH_pole_SET_evaluator_IS_actual_count profile mode state).symm

theorem network_gamma_evaluator_native (profile : NumericCycleProfile) (mode : Bool)
    (state : ElectionSPFiniteNetworkState) :
    networkGammaEvaluator generatedNetworkAlgebra profile mode state =
      electionSPNumericGammaEvaluator profile mode state :=
  ((network_recursive_stage_native (numericCycleProfileWeight profile)).gamma profile rfl mode state).trans
    (election_sp_unfuelled_ENTIRE_BOTH_pole_Gamma_evaluator_IS_actual_count profile mode state).symm

theorem network_gamma_table_native : networkGammaEvaluator generatedNetworkAlgebra = electionSPNumericGammaEvaluator := by
  funext profile mode state
  exact network_gamma_evaluator_native profile mode state

#print axioms uniform_finite_network_counting_package
end ReducibleFlow.Statement
