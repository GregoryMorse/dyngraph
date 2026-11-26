module
public import PartitionRMTModels
public import PartitionRecursionPackages
public import OwnerRMTPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem partition_ring_numerator_owner (profile : NumericCycleProfile) (n : Nat) :
    partitionRingNumerator generatedNetworkAlgebra profile n = ownerRingNumerator generatedNetworkAlgebra profile n := by
  unfold partitionRingNumerator ownerRingNumerator
  rw [partition_gamma_table_owner]

theorem partition_ring_degree_owner (profile : NumericCycleProfile) (degree : Nat) :
    partitionRingDegree generatedNetworkAlgebra profile degree = ownerRingDegree generatedNetworkAlgebra profile degree := by
  unfold partitionRingDegree ownerRingDegree
  rw [partition_ring_numerator_owner]

theorem partition_ring_count_owner (profile : NumericCycleProfile) :
    partitionRingCount generatedNetworkAlgebra profile = ownerRingCount generatedNetworkAlgebra profile := by
  unfold partitionRingCount ownerRingCount
  apply congrArg populationSum
  funext degree
  exact partition_ring_degree_owner profile degree.val

theorem partition_open_degree_owner :
    partitionOpenDegree generatedNetworkAlgebra = ownerOpenDegree generatedNetworkAlgebra := by
  funext profile mode degree state
  unfold partitionOpenDegree ownerOpenDegree
  rw [partition_gamma_table_owner]

theorem partition_marked_frame_owner {U : Type} (vertices : FiniteListing U) {action : LabelIso U U} {exchange : Bool}
    (frame : ElectionSPFixedProfileFrame action exchange) (target : ElectionSPFiniteNetworkState) :
    partitionMarkedFrame generatedNetworkAlgebra vertices frame target = ownerMarkedFrame generatedNetworkAlgebra vertices frame target := by
  unfold partitionMarkedFrame ownerMarkedFrame
  rw [partition_series_table_owner]

theorem partition_marked_count_owner (profile : NumericCycleProfile) (exchange : Bool) :
    partitionMarkedCount generatedNetworkAlgebra profile exchange = ownerMarkedCount generatedNetworkAlgebra profile exchange := by
  unfold partitionMarkedCount ownerMarkedCount
  letI := network_state_finite generatedNetworkAlgebra
  apply congrArg populationSum
  funext target
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  exact partition_marked_frame_owner _ frame target

theorem partition_marked_total_owner (profile : NumericCycleProfile) :
    partitionMarkedTotal generatedNetworkAlgebra profile = ownerMarkedTotal generatedNetworkAlgebra profile := by
  unfold partitionMarkedTotal ownerMarkedTotal
  rw [partition_marked_count_owner, partition_marked_count_owner]

theorem partition_incidence_pair_owner (selected remainder : NumericCycleProfile) (exchange : Bool) (degree : Nat) :
    partitionIncidencePair generatedNetworkAlgebra selected remainder exchange degree =
      ownerIncidencePair generatedNetworkAlgebra selected remainder exchange degree := by
  unfold partitionIncidencePair ownerIncidencePair
  rw [partition_open_degree_owner, partition_gamma_table_owner]

theorem partition_incidence_convolution_owner (profile : NumericCycleProfile) (exchange : Bool) (degree : Nat) :
    partitionIncidenceConvolution generatedNetworkAlgebra profile exchange degree =
      ownerIncidenceConvolution generatedNetworkAlgebra profile exchange degree := by
  unfold partitionIncidenceConvolution ownerIncidenceConvolution
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [partition_incidence_pair_owner]

theorem partition_incidence_degree_owner (profile : NumericCycleProfile) (degree : Nat) :
    partitionIncidenceDegree generatedNetworkAlgebra profile degree = ownerIncidenceDegree generatedNetworkAlgebra profile degree := by
  unfold partitionIncidenceDegree ownerIncidenceDegree
  rw [partition_incidence_convolution_owner, partition_incidence_convolution_owner]

theorem partition_incidence_count_owner (profile : NumericCycleProfile) :
    partitionIncidenceCount generatedNetworkAlgebra profile = ownerIncidenceCount generatedNetworkAlgebra profile := by
  unfold partitionIncidenceCount ownerIncidenceCount
  apply congrArg populationSum
  funext degree
  exact partition_incidence_degree_owner profile degree.val

theorem partition_full_block_owner : partitionFullBlockIndex generatedNetworkAlgebra = ownerFullBlockIndex generatedNetworkAlgebra := by
  funext bound
  have rings := funext partition_ring_count_owner
  have marked := funext partition_marked_total_owner
  have incidence := funext partition_incidence_count_owner
  unfold partitionFullBlockIndex ownerFullBlockIndex
  rw [rings, marked, incidence]

theorem partition_full_block_tree_package : BlockTreeSpecification (partitionFullBlockIndex generatedNetworkAlgebra) := by
  rw [partition_full_block_owner]
  exact owner_full_block_tree_package

theorem partition_full_unpointed_counting_package : PartitionFullUnpointedCounting :=
  ⟨generatedNetworkAlgebra, generated_network_algebra_laws, generated_network_algebra_semantics,
    generated_network_physical_package, partition_recursive_stage_physical, partition_full_block_tree_package⟩

#print axioms partition_full_unpointed_counting_package
end ReducibleFlow.Statement
