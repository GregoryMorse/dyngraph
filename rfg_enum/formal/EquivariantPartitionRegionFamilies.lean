module
public import EquivariantSections
public import EquivariantSaturatedPartitions
public import PointedRegionTransport
public import PartitionBlockChoices

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def equivariantPartitionFiberStep {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (block : Quotient partition.val) :
    LabelIso (PartitionBlock partition.val block)
      (PartitionBlock partition.val ((equivariantPartitionBlockPermutation partition).forward block)) where
  forward v := ⟨permutation.forward v.val,
    congrArg (equivariantPartitionBlockPermutation partition).forward v.property⟩
  backward v := ⟨permutation.backward v.val, by
    have same := congrArg (equivariantPartitionBlockPermutation partition).backward v.property
    exact same.trans ((equivariantPartitionBlockPermutation partition).left_inverse block)⟩
  left_inverse v := Subtype.ext (permutation.left_inverse v.val)
  right_inverse v := Subtype.ext (permutation.right_inverse v.val)

noncomputable def equivariantPartitionRegionStep (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (block : Quotient partition.val) :
    PointedRegion (PartitionBlock partition.val block) →
      PointedRegion (PartitionBlock partition.val ((equivariantPartitionBlockPermutation partition).forward block)) :=
  transportPointedRegion (equivariantPartitionFiberStep partition block)
    (partitionBlockListing vertices partition.val ((equivariantPartitionBlockPermutation partition).forward block))

abbrev EquivariantPartitionRegionFamily (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :=
  EquivariantSection (equivariantPartitionBlockPermutation partition)
    (fun block => PointedRegion (PartitionBlock partition.val block))
    (equivariantPartitionRegionStep vertices partition)

noncomputable def equivariantPartitionRegionFamilyListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    FiniteListing (EquivariantPartitionRegionFamily vertices partition) :=
  equivariantSectionListing (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition)
    (fun block => PointedRegion (PartitionBlock partition.val block))
    (fun block => pointedRegionListing (partitionBlockListing vertices partition.val block))
    (equivariantPartitionRegionStep vertices partition)

/-- These are complete pointed strongly connected region decorations on
the actual quotient blocks, with the full permutation covariance. -/
abbrev EquivariantDecoratedPartition (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  Sigma (fun partition : EquivariantSetPartition permutation => EquivariantPartitionRegionFamily vertices partition)

noncomputable def equivariantDecoratedPartitionListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (EquivariantDecoratedPartition vertices permutation) :=
  sigmaListing (equivariantSetPartitionListing vertices permutation)
    (equivariantPartitionRegionFamilyListing vertices)

theorem equivariant_partition_region_split_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :
    finiteCardinality ⟨equivariantPartitionRegionFamilyListing vertices partition⟩ =
      finiteCardinality ⟨equivariantSectionListing
        (subtypeListing (quotientListing vertices partition.val)
          (equivariantPartitionBlockSelection partition selected saturated).val)
        (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
          (equivariantPartitionBlockSelection partition selected saturated))
        (fun block => PointedRegion (PartitionBlock partition.val block.val))
        (fun block => pointedRegionListing (partitionBlockListing vertices partition.val block.val))
        (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
          (equivariantPartitionBlockSelection partition selected saturated)
          (fun block => PointedRegion (PartitionBlock partition.val block))
          (equivariantPartitionRegionStep vertices partition))⟩ *
      finiteCardinality ⟨equivariantSectionListing
        (subtypeListing (quotientListing vertices partition.val)
          (fun block => ¬ (equivariantPartitionBlockSelection partition selected saturated).val block))
        (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
          (complementInvariantPredicate (equivariantPartitionBlockPermutation partition)
            (equivariantPartitionBlockSelection partition selected saturated)))
        (fun block => PointedRegion (PartitionBlock partition.val block.val))
        (fun block => pointedRegionListing (partitionBlockListing vertices partition.val block.val))
        (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
          (complementInvariantPredicate (equivariantPartitionBlockPermutation partition)
            (equivariantPartitionBlockSelection partition selected saturated))
          (fun block => PointedRegion (PartitionBlock partition.val block))
          (equivariantPartitionRegionStep vertices partition))⟩ :=
  equivariant_section_split_count (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition) (equivariantPartitionBlockSelection partition selected saturated)
    (fun block => PointedRegion (PartitionBlock partition.val block))
    (fun block => pointedRegionListing (partitionBlockListing vertices partition.val block))
    (equivariantPartitionRegionStep vertices partition)

end ReducibleFlow.Formal

