module
public import NetworkUnpointedModels
public import NetworkIncidencePackages
public import UnpointedFunctionalPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem network_block_index_bridge (bound : Nat) :
    networkBlockIndex generatedNetworkAlgebra bound = cRMTBlock bound := by
  have rings : networkRingCount generatedNetworkAlgebra = electionRMTNumericGlobalOriginalRCount :=
    funext network_ring_count_native
  have marked : networkMarkedTotal generatedNetworkAlgebra = electionRMTGlobalMExplicitPoleProfileCount :=
    funext network_marked_total_native
  have incidence : networkIncidenceCount generatedNetworkAlgebra = electionRMTNumericGlobalOriginalRMCount :=
    funext network_incidence_count_native
  unfold networkBlockIndex cRMTBlock cPartitionRMTBlock
  rw [rings, marked, incidence]

theorem network_block_body_bridge (pointed : Bool) (bound : Nat) :
    networkBlockBody generatedNetworkAlgebra pointed bound = cBlockBody pointed bound := by
  cases pointed with
  | false => exact network_block_index_bridge bound
  | true =>
    change cPoint bound (networkBlockIndex generatedNetworkAlgebra (bound+1)) = _
    rw [network_block_index_bridge]
    rfl

theorem network_root_step_bridge (bound : Nat) :
    networkRootStep generatedNetworkAlgebra bound = cUnpointedRootStep bound := by
  funext root
  unfold networkRootStep cUnpointedRootStep
  rw [network_block_body_bridge]

theorem network_root_index_bridge (bound : Nat) :
    networkRootIndex generatedNetworkAlgebra bound = cUnpointedRoot bound := by
  unfold networkRootIndex cUnpointedRoot
  rw [network_root_step_bridge]

theorem network_unpointed_index_bridge (bound : Nat) :
    networkUnpointedIndex generatedNetworkAlgebra bound = cUnpointedIndex bound := by
  unfold networkUnpointedIndex cUnpointedIndex
  rw [network_root_index_bridge, network_block_body_bridge, network_block_body_bridge]

theorem network_unpointed_coefficient_bridge (bound : Nat) (profile : NumericCycleProfile) :
    networkUnpointedCoefficient generatedNetworkAlgebra bound profile = cUnpointedCoefficient bound profile := by
  unfold networkUnpointedCoefficient cUnpointedCoefficient
  rw [network_unpointed_index_bridge]

theorem network_derangement_bridge (bound : Nat) :
    networkDerangementIndex generatedNetworkAlgebra bound = cDerangementIndex bound := by
  unfold networkDerangementIndex cDerangementIndex
  rw [network_block_index_bridge]

theorem network_unpointed_package : NetworkUnpointedSpecification generatedNetworkAlgebra := by
  constructor
  · intro bound
    rw [network_root_index_bridge]
    exact c_unpointed_converges bound
  · intro bound profile positive within
    rw [network_unpointed_coefficient_bridge]
    exact c_unpointed_coefficient bound profile positive within
  · intro first last profile positive left right
    rw [network_unpointed_coefficient_bridge, network_unpointed_coefficient_bridge]
    exact unpointed_functional_package.compatible first last profile positive left right
  · intro bound
    rw [network_derangement_bridge, network_unpointed_index_bridge]
    exact c_unpointed_specialization bound
  · intro bound profile positive within absent
    rw [network_derangement_bridge]
    exact c_derangement_coefficient bound profile positive within absent

theorem finite_algebra_unpointed_counting_package : FiniteAlgebraUnpointedCounting :=
  ⟨generatedNetworkAlgebra, generated_network_algebra_laws, generated_network_algebra_semantics,
    generated_network_physical_package, network_recursive_stage_physical, network_unpointed_package⟩

#print axioms finite_algebra_unpointed_counting_package
end ReducibleFlow.Statement
