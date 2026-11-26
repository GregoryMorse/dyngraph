module
public import NetworkMarkedModels
public import NetworkRingPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem network_frame_state_native {U : Type} (vertices : FiniteListing U)
    {action : LabelIso U U} {exchange : Bool} (frame : ElectionSPFixedProfileFrame action exchange)
    (codes : ElectionSPBranchBlockOrbit frame.partition → ElectionSPFiniteNetworkState) :
    (networkFrameState generatedNetworkAlgebra vertices frame codes).val =
      electionSPFiniteReturnFrameNative vertices frame codes := by
  unfold networkFrameState electionSPFiniteReturnFrameNative
  rw [generated_parallel_word_bridge, election_sp_orbit_weight_ENTIRE_fold_map]
  dsimp only [id_eq]
  have weights : (fun orbit => networkOrbitWeight generatedNetworkAlgebra exchange
      (ElectionSPBranchBlockCyclePeriod vertices frame.partition orbit) (codes orbit)) =
    (fun orbit => electionSPFiniteOrbitWeight exchange
      (ElectionSPBranchBlockCyclePeriod vertices frame.partition orbit) (codes orbit)) := by
    funext orbit
    exact generated_orbit_weight_bridge exchange _ (codes orbit)
  rw [weights]
  rfl

theorem network_marked_frame_native {U : Type} (vertices : FiniteListing U)
    {action : LabelIso U U} {exchange : Bool} (frame : ElectionSPFixedProfileFrame action exchange)
    (target : ElectionSPFiniteNetworkState) :
    networkMarkedFrame generatedNetworkAlgebra vertices frame target =
      electionRMTMarkedMNumericFrameCoefficient vertices frame target.val := by
  letI := network_state_finite generatedNetworkAlgebra
  letI := network_branch_orbits_finite vertices frame.partition
  unfold networkMarkedFrame
  have moved := population_subtype_sum_iff
    (fun codes : ElectionSPBranchBlockOrbit frame.partition → ElectionSPFiniteNetworkState =>
      (generatedNetworkAlgebra.accept (networkFrameState generatedNetworkAlgebra vertices frame codes) = true ∧
        3 ≤ electionRMTMarkedMPartitionPortCount vertices frame.partition.val frame.forward frame.backward) ∧
      networkFrameState generatedNetworkAlgebra vertices frame codes = target)
    (ElectionRMTMarkedMFrameNativeFilter vertices frame target.val)
    (fun codes => by
      change (electionOriginalExecutableStateAccept (networkFrameState generatedNetworkAlgebra vertices frame codes).val = true ∧ _) ∧ _ ↔ _
      rw [Subtype.ext_iff, network_frame_state_native]
      rfl)
    (fun codes => populationProduct (fun orbit => networkSeriesEvaluator generatedNetworkAlgebra
      (actualPermutationNumericProfile
        (partitionBlockListing vertices frame.partition.val (strongSetOrbitBase frame.partition orbit))
        (electionSPBranchOrbitReturn vertices frame.partition orbit))
      (networkPoleParity exchange (ElectionSPBranchBlockCyclePeriod vertices frame.partition orbit)) (codes orbit)))
  refine moved.trans ?_
  rw [listing_sum (subtypeListing (generalPiListing
    (equivariantPartitionBlockOrbitListing vertices frame.partition)
    (fun _ => electionSPFiniteGeneratedStateListing)) (ElectionRMTMarkedMFrameNativeFilter vertices frame target.val))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro codes _
  rw [listing_product (equivariantPartitionBlockOrbitListing vertices frame.partition)]
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  rw [network_series_evaluator_native, network_pole_parity_bridge]
  rfl

theorem network_marked_native (profile : NumericCycleProfile) (exchange : Bool)
    (target : ElectionSPFiniteNetworkState) :
    networkMarkedNative generatedNetworkAlgebra profile exchange target =
      electionRMTMarkedMNumericNativeEvaluator profile exchange target.val := by
  unfold networkMarkedNative electionRMTMarkedMNumericNativeEvaluator electionRMTMarkedMPhysicalNativeEvaluator
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  exact network_marked_frame_native _ frame target

theorem network_marked_count_native (profile : NumericCycleProfile) (exchange : Bool) :
    networkMarkedCount generatedNetworkAlgebra profile exchange = electionRMTMarkedMNumericFixedCount profile exchange := by
  letI := network_state_finite generatedNetworkAlgebra
  unfold networkMarkedCount
  rw [listing_sum electionSPFiniteGeneratedStateListing]
  unfold electionRMTMarkedMNumericFixedCount
  apply congrArg List.sum
  apply List.map_congr_left
  intro state _
  exact network_marked_native profile exchange state

theorem network_marked_total_native (profile : NumericCycleProfile) :
    networkMarkedTotal generatedNetworkAlgebra profile = electionRMTGlobalMExplicitPoleProfileCount profile := by
  unfold networkMarkedTotal electionRMTGlobalMExplicitPoleProfileCount
  rw [network_marked_count_native, network_marked_count_native]

#print axioms network_marked_total_native
end ReducibleFlow.Statement
