module
public import EquivariantReachableInventoryConvolution
public import EquivariantAcyclicInventoryRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V W : Type u} {P : Type p}

open Classical

theorem equivariant_partition_reachable_core_number_relabel (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) :
    EquivariantPartitionReachableCoreNumber pools poolPermutation source partition =
      EquivariantPartitionReachableCoreNumber pools poolPermutation target
        (relabelEquivariantSetPartition labels first second commutes partition) :=
  equivariant_reachable_pool_header_count_relabel pools source target
    (quotientListing source partition.val) (quotientListing target (relabelSetoid labels partition.val))
    labels (unrootedQuotientLabels labels partition.val)
    (Quotient.mk partition.val) (Quotient.mk (relabelSetoid labels partition.val))
    (fun _ => rfl) first second (equivariantPartitionBlockPermutation partition)
    (equivariantPartitionBlockPermutation (relabelEquivariantSetPartition labels first second commutes partition))
    poolPermutation commutes (relabeled_partition_blocks_commute labels first second commutes partition)

theorem equivariant_reachable_inventory_number_relabel (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) (inventory : Nat → Nat) :
    EquivariantReachableInventoryNumber pools poolPermutation source first inventory =
      EquivariantReachableInventoryNumber pools poolPermutation target second inventory := by
  have sourceCount := equivariant_reachable_inventory_count_sum pools poolPermutation source first inventory
  have targetCount := equivariant_reachable_inventory_count_sum pools poolPermutation target second inventory
  have transported := weighted_sum_relabel (equivariantSetPartitionListing source first)
    (equivariantSetPartitionListing target second) (equivariantPartitionRelabelLabels labels first second commutes)
    (fun partition => if PartitionBlockOrbitInventory source partition = inventory then
      EquivariantPartitionRegionNumber source partition *
        EquivariantPartitionReachableCoreNumber pools poolPermutation source partition else 0)
    (fun partition => if PartitionBlockOrbitInventory target partition = inventory then
      EquivariantPartitionRegionNumber target partition *
        EquivariantPartitionReachableCoreNumber pools poolPermutation target partition else 0) (by
      intro partition
      change (if PartitionBlockOrbitInventory source partition = inventory then
        EquivariantPartitionRegionNumber source partition *
          EquivariantPartitionReachableCoreNumber pools poolPermutation source partition else 0) =
        (if PartitionBlockOrbitInventory target (relabelEquivariantSetPartition labels first second commutes partition) = inventory then
          EquivariantPartitionRegionNumber target (relabelEquivariantSetPartition labels first second commutes partition) *
            EquivariantPartitionReachableCoreNumber pools poolPermutation target
              (relabelEquivariantSetPartition labels first second commutes partition) else 0)
      rw [partition_block_inventory_relabel source target labels first second commutes partition,
        equivariant_partition_region_number_relabel source target labels first second commutes partition,
        equivariant_partition_reachable_core_number_relabel pools poolPermutation source target labels first second commutes partition])
  exact sourceCount.trans (transported.trans targetCount.symm)

end ReducibleFlow.Formal

