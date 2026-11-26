module
public import EquivariantSignedMarkedInventoryRelabeling
public import EquivariantMarkedPoolRelabeling
public import EquivariantMarkedReachableInventoryConvolution
public import EquivariantInventorySupportRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V W : Type u} {P : Type p}

noncomputable def equivariantMarkedInventorySupportRelabelLabels (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex))
    (left : InvariantPredicate first) (right : InvariantPredicate second)
    (marks : ∀ vertex, right.val (labels.forward vertex) ↔ left.val vertex) :
    LabelIso (EquivariantMarkedPartitionInventorySupport source first left)
      (EquivariantMarkedPartitionInventorySupport target second right) :=
  finiteTagImageRelabelLabels (equivariantMarkedPartitionRelabelLabels labels first second commutes left right marks)
    (fun partition => PartitionBlockOrbitInventory source partition.val)
    (fun partition => PartitionBlockOrbitInventory target partition.val)
    (fun partition => partition_block_inventory_relabel source target labels first second commutes partition.val)

theorem equivariant_marked_inventory_support_relabel_value (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex))
    (left : InvariantPredicate first) (right : InvariantPredicate second)
    (marks : ∀ vertex, right.val (labels.forward vertex) ↔ left.val vertex)
    (inventory : EquivariantMarkedPartitionInventorySupport source first left) :
    ((equivariantMarkedInventorySupportRelabelLabels source target labels first second commutes left right marks).forward inventory).val =
      inventory.val := rfl

theorem equivariant_saturated_sink_header_number_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex))
    (left : InvariantPredicate first) (right : InvariantPredicate second)
    (marks : ∀ vertex, right.val (labels.forward vertex) ↔ left.val vertex)
    (partition : EquivariantSaturatedMarkedSinkPartition first left) :
    finiteCardinality ⟨equivariantSaturatedSinkHeaderGraphListing source partition⟩ =
      finiteCardinality ⟨equivariantSaturatedSinkHeaderGraphListing target
        ((equivariantMarkedPartitionRelabelLabels labels first second commutes left right marks).forward partition)⟩ :=
  equivariant_marked_sink_header_count_relabel source target
    (quotientListing source partition.val.val) (quotientListing target (relabelSetoid labels partition.val.val))
    labels (unrootedQuotientLabels labels partition.val.val)
    (Quotient.mk partition.val.val) (Quotient.mk (relabelSetoid labels partition.val.val)) (fun _ => rfl)
    (equivariantPartitionBlockSelection partition.val left partition.property).val
    (equivariantPartitionBlockSelection
      ((equivariantMarkedPartitionRelabelLabels labels first second commutes left right marks).forward partition).val
      right ((equivariantMarkedPartitionRelabelLabels labels first second commutes left right marks).forward partition).property).val
    (equivariant_marked_partition_block_selection_relabel labels first second commutes left right marks partition)
    first second (equivariantPartitionBlockPermutation partition.val)
    (equivariantPartitionBlockPermutation (relabelEquivariantSetPartition labels first second commutes partition.val))
    commutes (relabeled_partition_blocks_commute labels first second commutes partition.val)

theorem equivariant_saturated_reachable_marked_core_number_relabel (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex))
    (left : InvariantPredicate first) (right : InvariantPredicate second)
    (marks : ∀ vertex, right.val (labels.forward vertex) ↔ left.val vertex)
    (partition : EquivariantSaturatedMarkedSinkPartition first left) :
    finiteCardinality ⟨equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation source partition⟩ =
      finiteCardinality ⟨equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation target
        ((equivariantMarkedPartitionRelabelLabels labels first second commutes left right marks).forward partition)⟩ :=
  equivariant_reachable_marked_pool_header_count_relabel pools source target
    (quotientListing source partition.val.val) (quotientListing target (relabelSetoid labels partition.val.val))
    labels (unrootedQuotientLabels labels partition.val.val)
    (Quotient.mk partition.val.val) (Quotient.mk (relabelSetoid labels partition.val.val)) (fun _ => rfl)
    (equivariantPartitionBlockSelection partition.val left partition.property).val
    (equivariantPartitionBlockSelection
      ((equivariantMarkedPartitionRelabelLabels labels first second commutes left right marks).forward partition).val
      right ((equivariantMarkedPartitionRelabelLabels labels first second commutes left right marks).forward partition).property).val
    (equivariant_marked_partition_block_selection_relabel labels first second commutes left right marks partition)
    first second (equivariantPartitionBlockPermutation partition.val)
    (equivariantPartitionBlockPermutation (relabelEquivariantSetPartition labels first second commutes partition.val))
    poolPermutation commutes (relabeled_partition_blocks_commute labels first second commutes partition.val)

theorem equivariant_fixed_marked_sink_inventory_number_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex))
    (left : InvariantPredicate first) (right : InvariantPredicate second)
    (marks : ∀ vertex, right.val (labels.forward vertex) ↔ left.val vertex) (inventory : Nat → Nat) :
    EquivariantFixedMarkedSinkInventoryNumber source first left inventory =
      EquivariantFixedMarkedSinkInventoryNumber target second right inventory :=
  equivariant_signed_marked_inventory_number_relabel source target labels first second commutes left right marks
    (fun partition => EquivariantSaturatedSinkHeaderGraph partition) (equivariantSaturatedSinkHeaderGraphListing source)
    (fun partition => EquivariantSaturatedSinkHeaderGraph partition) (equivariantSaturatedSinkHeaderGraphListing target)
    (equivariant_saturated_sink_header_number_relabel source target labels first second commutes left right marks) inventory

theorem equivariant_marked_reachable_inventory_number_relabel (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex))
    (left : InvariantPredicate first) (right : InvariantPredicate second)
    (marks : ∀ vertex, right.val (labels.forward vertex) ↔ left.val vertex) (inventory : Nat → Nat) :
    EquivariantMarkedReachableInventoryNumber pools poolPermutation source first left inventory =
      EquivariantMarkedReachableInventoryNumber pools poolPermutation target second right inventory :=
  equivariant_signed_marked_inventory_number_relabel source target labels first second commutes left right marks
    (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition poolPermutation)
    (equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation source)
    (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition poolPermutation)
    (equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation target)
    (equivariant_saturated_reachable_marked_core_number_relabel pools poolPermutation source target labels first second
      commutes left right marks) inventory

end ReducibleFlow.Formal

