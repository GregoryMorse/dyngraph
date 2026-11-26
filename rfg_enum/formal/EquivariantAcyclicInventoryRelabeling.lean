module
public import EquivariantAcyclicInventoryConvolution
public import EquivariantInventoryRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V W : Type u}

open Classical

theorem equivariant_partition_acyclic_core_number_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) :
    EquivariantPartitionAcyclicCoreNumber source partition =
      EquivariantPartitionAcyclicCoreNumber target (relabelEquivariantSetPartition labels first second commutes partition) :=
  equivariant_acyclic_header_count_relabel source target
    (quotientListing source partition.val) (quotientListing target (relabelSetoid labels partition.val))
    labels (unrootedQuotientLabels labels partition.val)
    (Quotient.mk partition.val) (Quotient.mk (relabelSetoid labels partition.val))
    (fun _ => rfl) first second (equivariantPartitionBlockPermutation partition)
    (equivariantPartitionBlockPermutation (relabelEquivariantSetPartition labels first second commutes partition))
    commutes (relabeled_partition_blocks_commute labels first second commutes partition)

theorem equivariant_acyclic_inventory_number_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) (inventory : Nat → Nat) :
    EquivariantAcyclicInventoryNumber source first inventory = EquivariantAcyclicInventoryNumber target second inventory := by
  have sourceCount := equivariant_acyclic_inventory_count_sum source first inventory
  have targetCount := equivariant_acyclic_inventory_count_sum target second inventory
  change EquivariantAcyclicInventoryNumber source first inventory =
    ((equivariantSetPartitionListing source first).elements.map (fun partition =>
      if PartitionBlockOrbitInventory source partition = inventory then
        EquivariantPartitionRegionNumber source partition * EquivariantPartitionAcyclicCoreNumber source partition else 0)).sum at sourceCount
  change EquivariantAcyclicInventoryNumber target second inventory =
    ((equivariantSetPartitionListing target second).elements.map (fun partition =>
      if PartitionBlockOrbitInventory target partition = inventory then
        EquivariantPartitionRegionNumber target partition * EquivariantPartitionAcyclicCoreNumber target partition else 0)).sum at targetCount
  have transported := weighted_sum_relabel (equivariantSetPartitionListing source first)
    (equivariantSetPartitionListing target second) (equivariantPartitionRelabelLabels labels first second commutes)
    (fun partition => if PartitionBlockOrbitInventory source partition = inventory then
      EquivariantPartitionRegionNumber source partition * EquivariantPartitionAcyclicCoreNumber source partition else 0)
    (fun partition => if PartitionBlockOrbitInventory target partition = inventory then
      EquivariantPartitionRegionNumber target partition * EquivariantPartitionAcyclicCoreNumber target partition else 0) (by
      intro partition
      change (if PartitionBlockOrbitInventory source partition = inventory then
        EquivariantPartitionRegionNumber source partition * EquivariantPartitionAcyclicCoreNumber source partition else 0) =
        (if PartitionBlockOrbitInventory target (relabelEquivariantSetPartition labels first second commutes partition) = inventory then
          EquivariantPartitionRegionNumber target (relabelEquivariantSetPartition labels first second commutes partition) *
            EquivariantPartitionAcyclicCoreNumber target (relabelEquivariantSetPartition labels first second commutes partition) else 0)
      rw [partition_block_inventory_relabel source target labels first second commutes partition,
        equivariant_partition_region_number_relabel source target labels first second commutes partition,
        equivariant_partition_acyclic_core_number_relabel source target labels first second commutes partition])
  exact sourceCount.trans (transported.trans targetCount.symm)

end ReducibleFlow.Formal

