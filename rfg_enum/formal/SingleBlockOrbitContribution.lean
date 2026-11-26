module
public import PartitionBlockOrbitPeriods
public import UnlabeledOrbitConfigurationCount

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def exactSingleBlockOrbitListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (length : Nat) (anchor : V) : FiniteListing (ExactSingleBlockOrbitPartition permutation length anchor) :=
  subtypeListing (equivariantSetPartitionListing vertices permutation) _

theorem exact_single_block_orbit_partition_count {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    finiteCardinality ⟨exactSingleBlockOrbitListing vertices permutation length
      (atlas.labels.backward (orbitCycleOrigin length sizes 0))⟩ = (length + 1) ^ slots := by
  let labels := exactSingleBlockOrbitLabels permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))
  exact (cardinality_bijection _ ⟨singleOrbitPartitionListing permutation length sizes atlas⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (single_orbit_partition_count permutation length sizes atlas)

def ExactSingleBlockOrbitRegionConfiguration (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) :=
  Sigma (fun partition : ExactSingleBlockOrbitPartition permutation length anchor =>
    EquivariantOrbitRegionFamily vertices
      (singleOrbitPartitionAssignment ((exactSingleBlockOrbitLabels permutation length anchor).forward partition)))

def exactSingleBlockOrbitRegionLabels (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) :
    LabelIso (ExactSingleBlockOrbitRegionConfiguration vertices permutation length anchor)
      (UnlabeledOrbitRegionConfiguration vertices permutation length anchor) where
  forward := fun data => ⟨(exactSingleBlockOrbitLabels permutation length anchor).forward data.fst, data.snd⟩
  backward := fun data => ⟨(exactSingleBlockOrbitLabels permutation length anchor).backward data.fst, data.snd⟩
  left_inverse := by intro data; cases data; rfl
  right_inverse := by intro data; cases data; rfl

noncomputable def exactSingleBlockOrbitRegionConfigurationListing {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    FiniteListing (ExactSingleBlockOrbitRegionConfiguration vertices permutation length
      (atlas.labels.backward (orbitCycleOrigin length sizes 0))) :=
  listingViaLabels (exactSingleBlockOrbitRegionLabels vertices permutation length
    (atlas.labels.backward (orbitCycleOrigin length sizes 0)))
    (unlabeledOrbitRegionConfigurationListing vertices permutation length sizes atlas)

theorem exact_single_block_orbit_region_count {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    finiteCardinality ⟨exactSingleBlockOrbitRegionConfigurationListing vertices permutation length sizes atlas⟩ =
      (length + 1) ^ slots * finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing sizes)
        (returnCyclePermutation sizes)⟩ := by
  let labels := exactSingleBlockOrbitRegionLabels vertices permutation length
    (atlas.labels.backward (orbitCycleOrigin length sizes 0))
  exact (cardinality_bijection _ ⟨unlabeledOrbitRegionConfigurationListing vertices permutation length sizes atlas⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (unlabeled_orbit_region_configuration_count vertices permutation length sizes atlas)

end ReducibleFlow.Formal

