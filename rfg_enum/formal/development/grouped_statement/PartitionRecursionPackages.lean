module
public import PartitionRecursionModels
public import PartitionSetPackages
public import OwnerRecursionPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem partition_stage_sets_native (mass : Nat) (previous : NetworkPriorStages generatedNetworkAlgebra mass)
    (correct : ∀ smaller proof, NetworkNativeCorrect smaller (previous smaller proof))
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile = mass)
    (mode : Bool) (state : ElectionSPFiniteNetworkState) :
    partitionStageSets generatedNetworkAlgebra mass previous profile same mode state =
      electionSPActualNumericSetGetter profile mode state := by
  unfold partitionStageSets
  rw [owner_stage_bounded_series_native mass previous correct profile same]
  exact partition_set_guarded_physical profile mode state

theorem partition_stage_gamma_native (mass : Nat) (previous : NetworkPriorStages generatedNetworkAlgebra mass)
    (correct : ∀ smaller proof, NetworkNativeCorrect smaller (previous smaller proof))
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile = mass)
    (mode : Bool) (state : ElectionSPFiniteNetworkState) :
    partitionStageGamma generatedNetworkAlgebra mass previous profile same mode state =
      electionSPActualNumericGammaGetter profile mode state := by
  have series : ownerStageSeries generatedNetworkAlgebra mass previous profile same mode =
      (fun code => electionSPActualNumericSeriesGetter profile mode code.val) := by
    funext code
    exact owner_stage_series_native mass previous correct profile same mode code
  have sets : partitionStageSets generatedNetworkAlgebra mass previous profile same mode =
      electionSPActualNumericSetGetter profile mode := by
    funext code
    exact partition_stage_sets_native mass previous correct profile same mode code
  unfold partitionStageGamma
  rw [series, sets]
  simpa only [same] using generated_gamma_cell_actual profile mode state

theorem partition_mass_step_native (mass : Nat) (previous : NetworkPriorStages generatedNetworkAlgebra mass)
    (correct : ∀ smaller proof, NetworkNativeCorrect smaller (previous smaller proof)) :
    NetworkNativeCorrect mass (partitionMassStep generatedNetworkAlgebra mass previous) :=
  ⟨owner_stage_series_native mass previous correct, partition_stage_sets_native mass previous correct,
    partition_stage_gamma_native mass previous correct⟩

theorem partition_recursive_stage_equation (machine : NetworkRecognizer) (mass : Nat) :
    partitionRecursiveStage machine mass =
      partitionMassStep machine mass (fun smaller _ => partitionRecursiveStage machine smaller) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf (partitionMassStep machine) mass

theorem partition_recursive_stage_native (mass : Nat) :
    NetworkNativeCorrect mass (partitionRecursiveStage generatedNetworkAlgebra mass) := by
  induction mass using Nat.strongRecOn with
  | ind mass previous =>
    rw [partition_recursive_stage_equation]
    exact partition_mass_step_native mass _ previous

theorem partition_recursive_stage_physical (mass : Nat) :
    NetworkMassCorrect generatedNetworkAlgebra mass (partitionRecursiveStage generatedNetworkAlgebra mass) := by
  have native := partition_recursive_stage_native mass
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

theorem uniform_partition_network_counting_package : UniformPartitionNetworkCounting :=
  ⟨generatedNetworkAlgebra, generated_network_algebra_laws, generated_network_algebra_semantics,
    generated_network_physical_package, partition_recursive_stage_physical⟩

theorem partition_series_table_owner :
    partitionSeriesEvaluator generatedNetworkAlgebra = ownerSeriesEvaluator generatedNetworkAlgebra := by
  funext profile mode state
  exact ((partition_recursive_stage_native (numericCycleProfileWeight profile)).series profile rfl mode state).trans
    ((owner_recursive_stage_native (numericCycleProfileWeight profile)).series profile rfl mode state).symm

theorem partition_gamma_table_owner :
    partitionGammaEvaluator generatedNetworkAlgebra = ownerGammaEvaluator generatedNetworkAlgebra := by
  funext profile mode state
  exact ((partition_recursive_stage_native (numericCycleProfileWeight profile)).gamma profile rfl mode state).trans
    ((owner_recursive_stage_native (numericCycleProfileWeight profile)).gamma profile rfl mode state).symm

#print axioms uniform_partition_network_counting_package
end ReducibleFlow.Statement
