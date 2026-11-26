module
public import BlockTreeModels
public import NetworkOwnerPackages
public import NetworkUnpointedPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem network_direct_block_index_bridge : networkDirectBlockIndex generatedNetworkAlgebra = cRMTBlock := by
  funext bound
  have same : networkDirectRingCount generatedNetworkAlgebra = networkRingCount generatedNetworkAlgebra :=
    funext network_direct_ring_count_bridge
  unfold networkDirectBlockIndex
  rw [same]
  exact network_block_index_bridge bound

theorem block_tree_body_native (pointed : Bool) (bound : Nat) :
    blockTreeBody cRMTBlock pointed bound = cBlockBody pointed bound := rfl

theorem block_tree_step_native (bound : Nat) : blockTreeStep cRMTBlock bound = cUnpointedRootStep bound := rfl

theorem block_tree_root_native (bound : Nat) : blockTreeRoot cRMTBlock bound = cUnpointedRoot bound := rfl

theorem block_tree_index_native (bound : Nat) : blockTreeIndex cRMTBlock bound = cUnpointedIndex bound := rfl

theorem block_tree_derangement_native (bound : Nat) : blockTreeDerangement cRMTBlock bound = cDerangementIndex bound := rfl

theorem block_tree_native_package : BlockTreeSpecification cRMTBlock := by
  constructor
  · intro bound
    rw [block_tree_root_native]
    exact c_unpointed_converges bound
  · intro bound profile positive within
    rw [block_tree_index_native]
    exact c_unpointed_coefficient bound profile positive within
  · intro first last profile positive left right
    rw [block_tree_index_native, block_tree_index_native]
    exact unpointed_functional_package.compatible first last profile positive left right
  · intro bound
    rw [block_tree_derangement_native, block_tree_index_native]
    exact c_unpointed_specialization bound
  · intro bound profile positive within absent
    rw [block_tree_derangement_native]
    exact c_derangement_coefficient bound profile positive within absent

theorem direct_block_tree_package : BlockTreeSpecification (networkDirectBlockIndex generatedNetworkAlgebra) := by
  rw [network_direct_block_index_bridge]
  exact block_tree_native_package

theorem direct_finite_algebra_unpointed_counting_package : DirectFiniteAlgebraUnpointedCounting :=
  ⟨generatedNetworkAlgebra, generated_network_algebra_laws, generated_network_algebra_semantics,
    generated_network_physical_package, network_recursive_stage_physical, direct_block_tree_package⟩

#print axioms direct_finite_algebra_unpointed_counting_package
end ReducibleFlow.Statement
