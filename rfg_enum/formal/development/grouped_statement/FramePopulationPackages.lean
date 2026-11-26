module
public import FramePopulationModels
public import PartitionRMTPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open scoped BigOperators

/-- Summing all fibers of an observation counts each retained object once. -/
theorem population_observation_sum {A B : Type} [Finite A] [Finite B]
    (observe : A → B) (keep : A → Prop) (weight : A → Nat) :
    populationSum (fun b : B => populationSum
      (fun a : {a : A // keep a ∧ observe a = b} => weight a.val)) =
      populationSum (fun a : {a : A // keep a} => weight a.val) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  letI : Fintype B := Fintype.ofFinite B
  letI (b : B) : Fintype {a : A // keep a ∧ observe a = b} := Fintype.ofFinite _
  letI : Fintype {a : A // keep a} := Fintype.ofFinite _
  let labels : (Sigma fun b : B => {a : A // keep a ∧ observe a = b}) ≃ {a : A // keep a} :=
    ⟨fun a => ⟨a.snd.val, a.snd.property.1⟩,
      fun a => ⟨observe a.val, ⟨a.val, a.property, rfl⟩⟩,
      by rintro ⟨b, a, good, same⟩; cases same; rfl,
      fun _ => rfl⟩
  unfold populationSum
  dsimp only
  refine (Fintype.sum_sigma (fun a : Sigma fun b : B =>
    {a : A // keep a ∧ observe a = b} => weight a.snd.val)).symm.trans ?_
  exact Fintype.sum_equiv labels _ _ (fun _ => rfl)

theorem population_sum_comm {A B : Type} [Finite A] [Finite B] (weight : A → B → Nat) :
    populationSum (fun a => populationSum (weight a)) =
      populationSum (fun b => populationSum (fun a => weight a b)) := by
  classical
  unfold populationSum
  exact Finset.sum_comm

theorem population_marked_frame_targets (machine : NetworkRecognizer) {U : Type} (vertices : FiniteListing U)
    {action : LabelIso U U} {exchange : Bool} (frame : ElectionSPFixedProfileFrame action exchange) :
    populationMarkedFrame machine vertices frame =
      (letI := network_state_finite machine
       populationSum (fun target => partitionMarkedFrame machine vertices frame target)) := by
  letI := network_state_finite machine
  letI := network_branch_orbits_finite vertices frame.partition
  unfold populationMarkedFrame partitionMarkedFrame
  exact (population_observation_sum (networkFrameState machine vertices frame)
    (fun codes => machine.accept (networkFrameState machine vertices frame codes) = true ∧
      3 ≤ electionRMTMarkedMPartitionPortCount vertices frame.partition.val frame.forward frame.backward)
    (fun codes => populationProduct (fun orbit => partitionSeriesEvaluator machine
      (actualPermutationNumericProfile
        (partitionBlockListing vertices frame.partition.val (strongSetOrbitBase frame.partition orbit))
        (electionSPBranchOrbitReturn vertices frame.partition orbit))
      (networkPoleParity exchange (ElectionSPBranchBlockCyclePeriod vertices frame.partition orbit)) (codes orbit)))).symm

theorem population_marked_count_partition (machine : NetworkRecognizer) (profile : NumericCycleProfile) (exchange : Bool) :
    populationMarkedCount machine profile exchange = partitionMarkedCount machine profile exchange := by
  let vertices := numericCycleProfileVertexListing profile
  let action := numericCycleProfilePermutation profile
  letI := network_state_finite machine
  letI := network_frames_finite vertices action exchange
  unfold populationMarkedCount
  simp_rw [population_marked_frame_targets]
  rw [population_sum_comm]
  unfold partitionMarkedCount
  apply congrArg populationSum
  funext target
  exact listing_sum (electionSPFixedProfileFrameListing vertices action exchange) _

theorem population_marked_total_partition (machine : NetworkRecognizer) (profile : NumericCycleProfile) :
    populationMarkedTotal machine profile = partitionMarkedTotal machine profile := by
  unfold populationMarkedTotal partitionMarkedTotal
  rw [population_marked_count_partition, population_marked_count_partition]

theorem population_full_block_partition (machine : NetworkRecognizer) :
    populationFullBlockIndex machine = partitionFullBlockIndex machine := by
  funext bound
  have marked := funext (population_marked_total_partition machine)
  unfold populationFullBlockIndex partitionFullBlockIndex
  rw [marked]

theorem population_full_unpointed_counting_package : PopulationFullUnpointedCounting := by
  refine ⟨generatedNetworkAlgebra, generated_network_algebra_laws, generated_network_algebra_semantics,
    generated_network_physical_package, partition_recursive_stage_physical, ?_⟩
  rw [population_full_block_partition]
  exact partition_full_block_tree_package

#print axioms population_full_unpointed_counting_package
end ReducibleFlow.Statement
