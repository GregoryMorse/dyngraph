module
public import CyclicDecoratedRegionFamilies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- An actual partition into a single permutation orbit of regions,
with every pointed region decorated and all decorations equivariant.
The position of the region containing the distinguished cycle vertex is
zero. The partition-injectivity theorem proves that this is a unique
normalization of the underlying unlabeled region partition. -/
def CyclicOrbitConfiguration {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :=
  Sigma (fun assignment : CyclicOrbitAssignment length sizes => CyclicDecoratedRegionFamily assignment)

noncomputable def cyclicOrbitConfigurationLabels {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :
    LabelIso (CyclicOrbitConfiguration length sizes) (CyclicOrbitRegionData length sizes) where
  forward := fun configuration => ⟨configuration.fst, (cyclicRegionFamilyLabels configuration.fst).forward configuration.snd⟩
  backward := fun data => ⟨data.fst, (cyclicRegionFamilyLabels data.fst).backward data.snd⟩
  left_inverse := fun configuration => congrArg (Sigma.mk configuration.fst)
    ((cyclicRegionFamilyLabels configuration.fst).left_inverse configuration.snd)
  right_inverse := fun data => congrArg (Sigma.mk data.fst)
    ((cyclicRegionFamilyLabels data.fst).right_inverse data.snd)

noncomputable def cyclicOrbitConfigurationListing {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :
    FiniteListing (CyclicOrbitConfiguration length sizes) :=
  listingViaLabels (cyclicOrbitConfigurationLabels length sizes) (cyclicOrbitRegionDataListing length sizes)

theorem cyclic_orbit_configuration_count {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :
    finiteCardinality ⟨cyclicOrbitConfigurationListing length sizes⟩ =
      (length + 1) ^ slots * finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing sizes)
        (returnCyclePermutation sizes)⟩ := by
  let labels := cyclicOrbitConfigurationLabels length sizes
  exact (cardinality_bijection _ ⟨cyclicOrbitRegionDataListing length sizes⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse).trans (cyclic_orbit_region_data_count length sizes)

theorem cyclic_orbit_configuration_fixed_header_count {slots : Nat} (length : Nat)
    (sizes : Fin (slots + 1) → Nat) (h : ReturnCycleVertex sizes)
    (fixed : (returnCyclePermutation sizes).forward h = h) :
    finiteCardinality ⟨cyclicOrbitConfigurationListing length sizes⟩ =
      (length + 1) ^ slots * (returnFixedCycleListing sizes).elements.length *
        finiteCardinality ⟨equivariantStrongRootedGraphListing (returnCycleVertexListing sizes)
          (returnCyclePermutation sizes) h⟩ := by
  rw [cyclic_orbit_configuration_count, pointed_equivariant_region_count _ _ fixed,
    return_cycle_fixed_point_count]
  exact (Nat.mul_assoc _ _ _).symm

theorem cyclic_orbit_configuration_no_fixed_header {slots : Nat} (length : Nat)
    (sizes : Fin (slots + 1) → Nat) (noFixed : ∀ i, sizes i ≠ 0) :
    finiteCardinality ⟨cyclicOrbitConfigurationListing length sizes⟩ = 0 := by
  rw [cyclic_orbit_configuration_count,
    pointed_equivariant_region_no_fixed_points (returnCycleVertexListing sizes) (returnCyclePermutation sizes)
      (fun h same => noFixed h.fst ((return_cycle_fixed_iff sizes h).mp same)), Nat.mul_zero]

end ReducibleFlow.Formal

