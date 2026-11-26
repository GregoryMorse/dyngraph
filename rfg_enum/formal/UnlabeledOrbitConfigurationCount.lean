module
public import CycleAtlasOrbitCounts
public import SingleOrbitPartitionNormalization

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Unlabeled region partitions, decorated on every actual vertex fiber.
The position assignment is recovered from the partition, not supplied
as part of the counted data. -/
def UnlabeledOrbitRegionConfiguration (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) :=
  Sigma (fun partition : SingleOrbitPartition permutation length anchor =>
    EquivariantOrbitRegionFamily vertices (singleOrbitPartitionAssignment partition))

noncomputable def singleOrbitPartitionListing {slots : Nat} (permutation : LabelIso V V)
    (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    FiniteListing (SingleOrbitPartition permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))) :=
  listingViaLabels (singleOrbitPartitionLabels permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0)))
    (cycleAtlasAssignmentListing permutation length sizes atlas)

noncomputable def unlabeledOrbitRegionConfigurationListing {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    FiniteListing (UnlabeledOrbitRegionConfiguration vertices permutation length
      (atlas.labels.backward (orbitCycleOrigin length sizes 0))) :=
  sigmaListing (singleOrbitPartitionListing permutation length sizes atlas)
    (fun partition => cycleAtlasRegionFamilyListing vertices permutation length sizes atlas
      (singleOrbitPartitionAssignment partition))

theorem single_orbit_partition_count {slots : Nat} (permutation : LabelIso V V)
    (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    finiteCardinality ⟨singleOrbitPartitionListing permutation length sizes atlas⟩ = (length + 1) ^ slots := by
  let labels := singleOrbitPartitionLabels permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0))
  exact (cardinality_bijection _ ⟨cycleAtlasAssignmentListing permutation length sizes atlas⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse).trans (cycle_atlas_assignment_count permutation length sizes atlas)

theorem unlabeled_orbit_region_configuration_count {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    finiteCardinality ⟨unlabeledOrbitRegionConfigurationListing vertices permutation length sizes atlas⟩ =
      (length + 1) ^ slots * finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing sizes)
        (returnCyclePermutation sizes)⟩ := by
  have count := cardinality_sigma (singleOrbitPartitionListing permutation length sizes atlas)
    (fun partition => ⟨cycleAtlasRegionFamilyListing vertices permutation length sizes atlas
      (singleOrbitPartitionAssignment partition)⟩) ⟨unlabeledOrbitRegionConfigurationListing vertices permutation length sizes atlas⟩
  have grouped := count.trans ((congrArg List.sum (List.map_congr_left (fun partition _ =>
    cycle_atlas_region_family_count vertices permutation length sizes atlas (singleOrbitPartitionAssignment partition)))).trans
      (sum_map_constant _ _))
  have size := (cardinality_from_listing ⟨singleOrbitPartitionListing permutation length sizes atlas⟩
    (singleOrbitPartitionListing permutation length sizes atlas)).symm.trans (single_orbit_partition_count permutation length sizes atlas)
  exact grouped.trans (congrArg (· * _) size)

theorem unlabeled_orbit_region_fixed_header_count {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (h : ReturnCycleVertex sizes) (fixed : (returnCyclePermutation sizes).forward h = h) :
    finiteCardinality ⟨unlabeledOrbitRegionConfigurationListing vertices permutation length sizes atlas⟩ =
      (length + 1) ^ slots * (returnFixedCycleListing sizes).elements.length *
        finiteCardinality ⟨equivariantStrongRootedGraphListing (returnCycleVertexListing sizes)
          (returnCyclePermutation sizes) h⟩ := by
  rw [unlabeled_orbit_region_configuration_count, pointed_equivariant_region_count _ _ fixed,
    return_cycle_fixed_point_count]
  exact (Nat.mul_assoc _ _ _).symm

end ReducibleFlow.Formal

