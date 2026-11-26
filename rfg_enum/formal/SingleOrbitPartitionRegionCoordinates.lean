module
public import PointedRegionFiberTransport
public import SingleBlockOrbitContribution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def singleOrbitBlockPositionLabels {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) : LabelIso (Quotient partition.val) (Fin (length + 1)) where
  forward := Quotient.lift (singleOrbitPartitionPosition partition)
    (fun a b same => (single_orbit_partition_position_relation partition a b).mp same)
  backward k := Quotient.mk partition.val ((permutation.power k.val).forward anchor)
  left_inverse := by
    intro block
    induction block using Quotient.inductionOn with
    | h v =>
      exact Quotient.sound (single_orbit_partition_position_member partition v)
  right_inverse k := equivariant_assignment_anchor_position permutation length anchor
    (singleOrbitPartitionAssignment partition) k

theorem single_orbit_block_positions_commute {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) (block : Quotient partition.val) :
    (singleOrbitBlockPositionLabels partition).forward
      ((equivariantPartitionBlockPermutation (singleOrbitEquivariantPartition partition)).forward block) =
    (cyclicPermutation (length + 1) (Nat.zero_lt_succ length)).forward
      ((singleOrbitBlockPositionLabels partition).forward block) := by
  induction block using Quotient.inductionOn with
  | h v => exact single_orbit_partition_position_next partition v

noncomputable def singleOrbitBlockFiberLabels {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) (block : Quotient partition.val) :
    LabelIso (PartitionBlock partition.val block)
      (OrbitAssignedRegion (singleOrbitPartitionAssignment partition)
        ((singleOrbitBlockPositionLabels partition).forward block)) where
  forward v := ⟨v.val, congrArg (singleOrbitBlockPositionLabels partition).forward v.property⟩
  backward v := ⟨v.val, label_iso_injective (singleOrbitBlockPositionLabels partition) v.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

theorem single_orbit_block_fiber_step_naturality {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) (block : Quotient partition.val) :
    ((singleOrbitBlockFiberLabels partition block).trans
      (orbitAssignedStep (singleOrbitPartitionAssignment partition)
        ((singleOrbitBlockPositionLabels partition).forward block))).trans
        (fiberEqualityLabels (OrbitAssignedRegion (singleOrbitPartitionAssignment partition))
          (single_orbit_block_positions_commute partition block).symm) =
    (equivariantPartitionFiberStep (singleOrbitEquivariantPartition partition) block).trans
      (singleOrbitBlockFiberLabels partition
        ((equivariantPartitionBlockPermutation (singleOrbitEquivariantPartition partition)).forward block)) := by
  apply label_iso_ext
  intro v
  apply Subtype.ext
  exact predicate_fiber_equality_value
    (fun v k => (singleOrbitPartitionAssignment partition).val v = k)
    (single_orbit_block_positions_commute partition block).symm _

noncomputable def singleOrbitBlockPointedRegionLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) (block : Quotient partition.val) :
    LabelIso (PointedRegion (PartitionBlock partition.val block))
      (PointedRegion (OrbitAssignedRegion (singleOrbitPartitionAssignment partition)
        ((singleOrbitBlockPositionLabels partition).forward block))) :=
  pointedRegionTransportLabels (singleOrbitBlockFiberLabels partition block)
    (partitionBlockListing vertices partition.val block)
    (orbitAssignedRegionListing vertices (singleOrbitPartitionAssignment partition)
      ((singleOrbitBlockPositionLabels partition).forward block))

noncomputable def singleOrbitPartitionRegionFamilyLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) :
    LabelIso (EquivariantPartitionRegionFamily vertices (singleOrbitEquivariantPartition partition))
      (EquivariantOrbitRegionFamily vertices (singleOrbitPartitionAssignment partition)) :=
  (equivariantSectionFiberLabels
    (equivariantPartitionBlockPermutation (singleOrbitEquivariantPartition partition))
    (fun block => PointedRegion (PartitionBlock partition.val block))
    (fun block => PointedRegion (OrbitAssignedRegion (singleOrbitPartitionAssignment partition)
      ((singleOrbitBlockPositionLabels partition).forward block)))
    (equivariantPartitionRegionStep vertices (singleOrbitEquivariantPartition partition))
    (reindexedSectionStep (singleOrbitBlockPositionLabels partition) _ _
      (single_orbit_block_positions_commute partition)
      (fun k => PointedRegion (OrbitAssignedRegion (singleOrbitPartitionAssignment partition) k))
      (fun k => transportPointedRegion (orbitAssignedStep (singleOrbitPartitionAssignment partition) k)
        (orbitAssignedRegionListing vertices (singleOrbitPartitionAssignment partition) (k + 1))))
    (singleOrbitBlockPointedRegionLabels vertices partition)
    (pointed_region_reindex_steps_commute (singleOrbitBlockPositionLabels partition) _ _
      (single_orbit_block_positions_commute partition)
      (PartitionBlock partition.val) (OrbitAssignedRegion (singleOrbitPartitionAssignment partition))
      (partitionBlockListing vertices partition.val)
      (orbitAssignedRegionListing vertices (singleOrbitPartitionAssignment partition))
      (equivariantPartitionFiberStep (singleOrbitEquivariantPartition partition))
      (orbitAssignedStep (singleOrbitPartitionAssignment partition))
      (singleOrbitBlockFiberLabels partition) (single_orbit_block_fiber_step_naturality partition))).trans
    (equivariantSectionReindexLabels (singleOrbitBlockPositionLabels partition) _ _
      (single_orbit_block_positions_commute partition)
      (fun k => PointedRegion (OrbitAssignedRegion (singleOrbitPartitionAssignment partition) k))
      (fun k => transportPointedRegion (orbitAssignedStep (singleOrbitPartitionAssignment partition) k)
        (orbitAssignedRegionListing vertices (singleOrbitPartitionAssignment partition) (k + 1)))).symm

end ReducibleFlow.Formal

