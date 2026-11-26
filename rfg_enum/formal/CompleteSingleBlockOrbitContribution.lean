module
public import SingleOrbitPartitionRegionCoordinates
public import EquivariantDecoratedPartitionCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev ExactSingleOrbitDecoratedPartition (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) :=
  Sigma (fun partition : ExactSingleBlockOrbitPartition permutation length anchor =>
    EquivariantPartitionRegionFamily vertices partition.val)

noncomputable def exactSingleOrbitDecoratedPartitionListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) :
    FiniteListing (ExactSingleOrbitDecoratedPartition vertices permutation length anchor) :=
  sigmaListing (exactSingleBlockOrbitListing vertices permutation length anchor)
    (fun partition => equivariantPartitionRegionFamilyListing vertices partition.val)

noncomputable def completeSingleBlockOrbitCoordinates (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (anchor : V) :
    LabelIso (ExactSingleOrbitDecoratedPartition vertices permutation length anchor)
      (ExactSingleBlockOrbitRegionConfiguration vertices permutation length anchor) where
  forward data := ⟨data.fst, (singleOrbitPartitionRegionFamilyLabels vertices
    ((exactSingleBlockOrbitLabels permutation length anchor).forward data.fst)).forward data.snd⟩
  backward data := ⟨data.fst, (singleOrbitPartitionRegionFamilyLabels vertices
    ((exactSingleBlockOrbitLabels permutation length anchor).forward data.fst)).backward data.snd⟩
  left_inverse := by
    intro data
    rcases data with ⟨partition, regions⟩
    exact congrArg (Sigma.mk partition) ((singleOrbitPartitionRegionFamilyLabels vertices
      ((exactSingleBlockOrbitLabels permutation length anchor).forward partition)).left_inverse regions)
  right_inverse := by
    intro data
    rcases data with ⟨partition, regions⟩
    exact congrArg (Sigma.mk partition) ((singleOrbitPartitionRegionFamilyLabels vertices
      ((exactSingleBlockOrbitLabels permutation length anchor).forward partition)).right_inverse regions)

/-- The phase contribution counts complete decorations on actual quotient
blocks, not merely a separate position-labeled surrogate family. -/
theorem complete_single_block_orbit_contribution {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    finiteCardinality ⟨exactSingleOrbitDecoratedPartitionListing vertices permutation length
      (atlas.labels.backward (orbitCycleOrigin length sizes 0))⟩ =
      (length + 1) ^ slots * finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing sizes)
        (returnCyclePermutation sizes)⟩ := by
  let labels := completeSingleBlockOrbitCoordinates vertices permutation length
    (atlas.labels.backward (orbitCycleOrigin length sizes 0))
  exact (cardinality_bijection _ ⟨exactSingleBlockOrbitRegionConfigurationListing vertices permutation length sizes atlas⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (exact_single_block_orbit_region_count vertices permutation length sizes atlas)

end ReducibleFlow.Formal

