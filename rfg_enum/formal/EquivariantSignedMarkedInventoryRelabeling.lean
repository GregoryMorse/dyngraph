module
public import EquivariantMarkedPartitionRelabeling
public import EquivariantSignedMarkedInventoryCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V W : Type u}

open Classical

theorem equivariant_signed_marked_inventory_number_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex))
    (left : InvariantPredicate first) (right : InvariantPredicate second)
    (marks : ∀ vertex, right.val (labels.forward vertex) ↔ left.val vertex)
    (leftHeaders : EquivariantSaturatedMarkedSinkPartition first left → Type w)
    (leftListings : ∀ partition, FiniteListing (leftHeaders partition))
    (rightHeaders : EquivariantSaturatedMarkedSinkPartition second right → Type z)
    (rightListings : ∀ partition, FiniteListing (rightHeaders partition))
    (counts : ∀ partition, finiteCardinality ⟨leftListings partition⟩ = finiteCardinality
      ⟨rightListings ((equivariantMarkedPartitionRelabelLabels labels first second commutes left right marks).forward partition)⟩)
    (inventory : Nat → Nat) :
    EquivariantSignedMarkedInventoryNumber source first left leftHeaders leftListings inventory =
      EquivariantSignedMarkedInventoryNumber target second right rightHeaders rightListings inventory := by
  rw [equivariant_signed_marked_inventory_partition_sum, equivariant_signed_marked_inventory_partition_sum]
  apply weighted_sum_relabel_integer
    (equivariantSaturatedMarkedSinkPartitionListing source first left)
    (equivariantSaturatedMarkedSinkPartitionListing target second right)
    (equivariantMarkedPartitionRelabelLabels labels first second commutes left right marks)
  intro partition
  unfold equivariantSignedMarkedPartitionWeight
  rw [partition_block_inventory_relabel source target labels first second commutes partition.val,
    equivariant_saturated_sink_partition_sign_relabel source target labels first second commutes left right marks partition,
    equivariant_partition_region_number_relabel source target labels first second commutes partition.val,
    counts partition]
  have underlying : relabelEquivariantSetPartition labels first second commutes partition.val =
      ((equivariantMarkedPartitionRelabelLabels labels first second commutes left right marks).forward partition).val := rfl
  rw [underlying]

end ReducibleFlow.Formal

