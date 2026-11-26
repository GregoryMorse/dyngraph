module
public import OwnerRMTOpenPackages
public import BlockTreePackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem owner_ring_numerator_old (profile : NumericCycleProfile) (n : Nat) :
    ownerRingNumerator generatedNetworkAlgebra profile n = networkDirectRingNumerator generatedNetworkAlgebra profile n := by
  unfold ownerRingNumerator networkDirectRingNumerator
  rw [owner_gamma_table_old]

theorem owner_ring_degree_old (profile : NumericCycleProfile) (degree : Nat) :
    ownerRingDegree generatedNetworkAlgebra profile degree = networkRingDegree generatedNetworkAlgebra profile degree := by
  unfold ownerRingDegree networkRingDegree
  rw [owner_ring_numerator_old, network_direct_ring_numerator_bridge]

theorem owner_ring_count_old (profile : NumericCycleProfile) :
    ownerRingCount generatedNetworkAlgebra profile = networkRingCount generatedNetworkAlgebra profile := by
  unfold ownerRingCount networkRingCount
  apply congrArg populationSum
  funext degree
  exact owner_ring_degree_old profile degree.val

theorem owner_marked_frame_old {U : Type} (vertices : FiniteListing U) {action : LabelIso U U} {exchange : Bool}
    (frame : ElectionSPFixedProfileFrame action exchange) (target : ElectionSPFiniteNetworkState) :
    ownerMarkedFrame generatedNetworkAlgebra vertices frame target = networkMarkedFrame generatedNetworkAlgebra vertices frame target := by
  unfold ownerMarkedFrame networkMarkedFrame
  rw [owner_series_table_old]

theorem owner_marked_count_old (profile : NumericCycleProfile) (exchange : Bool) :
    ownerMarkedCount generatedNetworkAlgebra profile exchange = networkMarkedCount generatedNetworkAlgebra profile exchange := by
  unfold ownerMarkedCount networkMarkedCount
  letI := network_state_finite generatedNetworkAlgebra
  apply congrArg populationSum
  funext target
  unfold networkMarkedNative
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  exact owner_marked_frame_old _ frame target

theorem owner_marked_total_old (profile : NumericCycleProfile) :
    ownerMarkedTotal generatedNetworkAlgebra profile = networkMarkedTotal generatedNetworkAlgebra profile := by
  unfold ownerMarkedTotal networkMarkedTotal
  rw [owner_marked_count_old, owner_marked_count_old]

theorem owner_incidence_pair_old (selected remainder : NumericCycleProfile) (exchange : Bool) (degree : Nat) :
    ownerIncidencePair generatedNetworkAlgebra selected remainder exchange degree =
      networkIncidencePair generatedNetworkAlgebra selected remainder exchange degree := by
  unfold ownerIncidencePair networkIncidencePair
  rw [owner_open_degree_old, owner_gamma_table_old]

theorem owner_incidence_convolution_old (profile : NumericCycleProfile) (exchange : Bool) (degree : Nat) :
    ownerIncidenceConvolution generatedNetworkAlgebra profile exchange degree =
      networkIncidenceConvolution generatedNetworkAlgebra profile exchange degree := by
  unfold ownerIncidenceConvolution networkIncidenceConvolution
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [owner_incidence_pair_old]

theorem owner_incidence_degree_old (profile : NumericCycleProfile) (degree : Nat) :
    ownerIncidenceDegree generatedNetworkAlgebra profile degree = networkIncidenceDegree generatedNetworkAlgebra profile degree := by
  unfold ownerIncidenceDegree networkIncidenceDegree
  rw [owner_incidence_convolution_old, owner_incidence_convolution_old]

theorem owner_incidence_count_old (profile : NumericCycleProfile) :
    ownerIncidenceCount generatedNetworkAlgebra profile = networkIncidenceCount generatedNetworkAlgebra profile := by
  unfold ownerIncidenceCount networkIncidenceCount
  apply congrArg populationSum
  funext degree
  exact owner_incidence_degree_old profile degree.val

theorem owner_full_block_bridge : ownerFullBlockIndex generatedNetworkAlgebra = cRMTBlock := by
  funext bound
  have rings : ownerRingCount generatedNetworkAlgebra = networkRingCount generatedNetworkAlgebra := funext owner_ring_count_old
  have marked : ownerMarkedTotal generatedNetworkAlgebra = networkMarkedTotal generatedNetworkAlgebra := funext owner_marked_total_old
  have incidence : ownerIncidenceCount generatedNetworkAlgebra = networkIncidenceCount generatedNetworkAlgebra := funext owner_incidence_count_old
  unfold ownerFullBlockIndex
  rw [rings, marked, incidence]
  exact network_block_index_bridge bound

theorem owner_full_block_tree_package : BlockTreeSpecification (ownerFullBlockIndex generatedNetworkAlgebra) := by
  rw [owner_full_block_bridge]
  exact block_tree_native_package

theorem owner_full_unpointed_counting_package : OwnerFullUnpointedCounting :=
  ⟨generatedNetworkAlgebra, generated_network_algebra_laws, generated_network_algebra_semantics,
    generated_network_physical_package, owner_recursive_stage_physical, owner_full_block_tree_package⟩

#print axioms owner_full_unpointed_counting_package
end ReducibleFlow.Statement
