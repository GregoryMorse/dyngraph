module
public import EquivariantBlockInventoryRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V W : Type u}

open Classical

def equivariantPartitionRelabelLabels (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) :
    LabelIso (EquivariantSetPartition first) (EquivariantSetPartition second) where
  forward := relabelEquivariantSetPartition labels first second commutes
  backward := relabelEquivariantSetPartition labels.symm second first
    (conjugate_backward_commutes labels first second commutes)
  left_inverse partition := Subtype.ext (relabel_setoid_roundtrip labels partition.val)
  right_inverse partition := Subtype.ext (relabel_setoid_roundtrip labels.symm partition.val)

theorem relabeled_partition_blocks_commute (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) (block : Quotient partition.val) :
    (unrootedQuotientLabels labels partition.val).forward
      ((equivariantPartitionBlockPermutation partition).forward block) =
    (equivariantPartitionBlockPermutation (relabelEquivariantSetPartition labels first second commutes partition)).forward
      ((unrootedQuotientLabels labels partition.val).forward block) := by
  induction block using Quotient.inductionOn with
  | h v => exact congrArg (Quotient.mk _) (commutes v)

theorem relabeled_partition_fiber_step_naturality (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) (block : Quotient partition.val) :
    ((unrootedBlockLabels labels partition.val block).trans
      (equivariantPartitionFiberStep (relabelEquivariantSetPartition labels first second commutes partition)
        ((unrootedQuotientLabels labels partition.val).forward block))).trans
      (fiberEqualityLabels (PartitionBlock (relabelSetoid labels partition.val))
        (relabeled_partition_blocks_commute labels first second commutes partition block).symm) =
    (equivariantPartitionFiberStep partition block).trans
      (unrootedBlockLabels labels partition.val ((equivariantPartitionBlockPermutation partition).forward block)) := by
  apply label_iso_ext
  intro v
  apply Subtype.ext
  exact (predicate_fiber_equality_value (fun v block => Quotient.mk (relabelSetoid labels partition.val) v = block)
    (relabeled_partition_blocks_commute labels first second commutes partition block).symm _).trans (commutes v.val).symm

noncomputable def relabeledPartitionPointedRegionLabels (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (partition : Setoid V) (block : Quotient partition) :
    LabelIso (PointedRegion (PartitionBlock partition block))
      (PointedRegion (PartitionBlock (relabelSetoid labels partition) ((unrootedQuotientLabels labels partition).forward block))) :=
  pointedRegionTransportLabels (unrootedBlockLabels labels partition block)
    (partitionBlockListing source partition block)
    (partitionBlockListing target (relabelSetoid labels partition) ((unrootedQuotientLabels labels partition).forward block))

noncomputable def equivariantPartitionRegionRelabelLabels (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) :
    LabelIso (EquivariantPartitionRegionFamily source partition)
      (EquivariantPartitionRegionFamily target (relabelEquivariantSetPartition labels first second commutes partition)) :=
  (equivariantSectionFiberLabels (equivariantPartitionBlockPermutation partition)
    (fun block => PointedRegion (PartitionBlock partition.val block))
    (fun block => PointedRegion (PartitionBlock (relabelSetoid labels partition.val)
      ((unrootedQuotientLabels labels partition.val).forward block)))
    (equivariantPartitionRegionStep source partition)
    (reindexedSectionStep (unrootedQuotientLabels labels partition.val) _ _
      (relabeled_partition_blocks_commute labels first second commutes partition)
      (fun block => PointedRegion (PartitionBlock (relabelSetoid labels partition.val) block))
      (equivariantPartitionRegionStep target (relabelEquivariantSetPartition labels first second commutes partition)))
    (relabeledPartitionPointedRegionLabels source target labels partition.val)
    (pointed_region_reindex_steps_commute (unrootedQuotientLabels labels partition.val) _ _
      (relabeled_partition_blocks_commute labels first second commutes partition)
      (PartitionBlock partition.val) (PartitionBlock (relabelSetoid labels partition.val))
      (partitionBlockListing source partition.val) (partitionBlockListing target (relabelSetoid labels partition.val))
      (equivariantPartitionFiberStep partition)
      (equivariantPartitionFiberStep (relabelEquivariantSetPartition labels first second commutes partition))
      (unrootedBlockLabels labels partition.val) (relabeled_partition_fiber_step_naturality labels first second commutes partition))).trans
    (equivariantSectionReindexLabels (unrootedQuotientLabels labels partition.val) _ _
      (relabeled_partition_blocks_commute labels first second commutes partition)
      (fun block => PointedRegion (PartitionBlock (relabelSetoid labels partition.val) block))
      (equivariantPartitionRegionStep target (relabelEquivariantSetPartition labels first second commutes partition))).symm

theorem equivariant_partition_region_number_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) :
    EquivariantPartitionRegionNumber source partition =
      EquivariantPartitionRegionNumber target (relabelEquivariantSetPartition labels first second commutes partition) := by
  let regionLabels := equivariantPartitionRegionRelabelLabels source target labels first second commutes partition
  exact cardinality_bijection _ _ regionLabels.forward regionLabels.backward regionLabels.left_inverse regionLabels.right_inverse

theorem partition_block_inventory_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) :
    PartitionBlockOrbitInventory source partition =
      PartitionBlockOrbitInventory target (relabelEquivariantSetPartition labels first second commutes partition) :=
  permutation_orbit_inventory_relabel (quotientListing source partition.val)
    (quotientListing target (relabelSetoid labels partition.val)) (unrootedQuotientLabels labels partition.val)
    (equivariantPartitionBlockPermutation partition)
    (equivariantPartitionBlockPermutation (relabelEquivariantSetPartition labels first second commutes partition))
    (relabeled_partition_blocks_commute labels first second commutes partition)

theorem equivariant_decorated_inventory_number_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) (inventory : Nat → Nat) :
    EquivariantDecoratedInventoryNumber source first inventory = EquivariantDecoratedInventoryNumber target second inventory := by
  have counted := weighted_sum_relabel (equivariantSetPartitionListing source first) (equivariantSetPartitionListing target second)
    (equivariantPartitionRelabelLabels labels first second commutes)
    (fun partition => if PartitionBlockOrbitInventory source partition = inventory then EquivariantPartitionRegionNumber source partition else 0)
    (fun partition => if PartitionBlockOrbitInventory target partition = inventory then EquivariantPartitionRegionNumber target partition else 0)
    (fun partition => by
      rw [partition_block_inventory_relabel source target labels first second commutes partition,
        equivariant_partition_region_number_relabel source target labels first second commutes partition]
      rfl)
  exact (equivariant_decorated_inventory_count_sum source first inventory).trans
    (counted.trans (equivariant_decorated_inventory_count_sum target second inventory).symm)

end ReducibleFlow.Formal

