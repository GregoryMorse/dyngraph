module
public import NumericOrdinaryProfileTransitions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def unitPoolNumericProfile : NumericCycleProfile where
  bound := 1
  multiplicity := singletonOrbitInventory 1
  zero := rfl
  outside := by
    intro length beyond
    have different : 1 ≠ length := by omega
    simp [singletonOrbitInventory, different]

theorem actual_unit_pool_numeric_inventory :
    (actualPermutationNumericProfile unitListing sourceRootPoolPermutation).multiplicity =
      unitPoolNumericProfile.multiplicity := by
  funext length
  have transitive : ∀ vertex : Unit, SamePermutationOrbit sourceRootPoolPermutation () vertex := by
    intro vertex
    cases vertex
    exact same_permutation_orbit_refl sourceRootPoolPermutation ()
  have counted := transitive_permutation_inventory unitListing sourceRootPoolPermutation () transitive length
  rw [cardinality_from_listing ⟨unitListing⟩ unitListing] at counted
  exact counted

theorem unit_pool_inventory_kernel_cell_model (profile output : NumericCycleProfile) :
    poolInventoryKernelCell unitPoolNumericProfile profile output =
      numericPoolInventoryKernel (actualPermutationNumericProfile unitListing sourceRootPoolPermutation)
        profile output.multiplicity :=
  (pool_inventory_kernel_cell_model unitPoolNumericProfile profile output).trans
    (numeric_pool_inventory_kernel_profile_invariant unitPoolNumericProfile
      (actualPermutationNumericProfile unitListing sourceRootPoolPermutation) profile profile
      actual_unit_pool_numeric_inventory.symm rfl output.multiplicity)

end ReducibleFlow.Formal

