module
public import EquivariantInventoryRelabeling
public import EquivariantMarkedBlockOrbitSigns

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V W : Type u}

theorem partition_saturated_relabel_iff (labels : LabelIso V W) (partition : Setoid V)
    (first : V → Prop) (second : W → Prop)
    (marks : ∀ vertex, second (labels.forward vertex) ↔ first vertex) :
    PartitionSaturated (relabelSetoid labels partition) second ↔ PartitionSaturated partition first := by
  constructor
  · intro saturated a b related
    have transported : (relabelSetoid labels partition).r (labels.forward a) (labels.forward b) := by
      change partition.r (labels.backward (labels.forward a)) (labels.backward (labels.forward b))
      rw [labels.left_inverse, labels.left_inverse]
      exact related
    exact (marks a).symm.trans ((saturated _ _ transported).trans (marks b))
  · intro saturated a b related
    change partition.r (labels.backward a) (labels.backward b) at related
    have firstMark : second a ↔ first (labels.backward a) := by
      have compatibility := marks (labels.backward a)
      rw [labels.right_inverse] at compatibility
      exact compatibility
    have secondMark : second b ↔ first (labels.backward b) := by
      have compatibility := marks (labels.backward b)
      rw [labels.right_inverse] at compatibility
      exact compatibility
    exact firstMark.trans ((saturated _ _ related).trans secondMark.symm)

def equivariantMarkedPartitionRelabelLabels (labels : LabelIso V W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex))
    (left : InvariantPredicate first) (right : InvariantPredicate second)
    (marks : ∀ vertex, right.val (labels.forward vertex) ↔ left.val vertex) :
    LabelIso (EquivariantSaturatedMarkedSinkPartition first left)
      (EquivariantSaturatedMarkedSinkPartition second right) :=
  markedSubtypeLabels (equivariantPartitionRelabelLabels labels first second commutes)
    (fun partition => PartitionSaturated partition.val left.val)
    (fun partition => PartitionSaturated partition.val right.val)
    (fun partition => partition_saturated_relabel_iff labels partition.val left.val right.val marks)

theorem equivariant_marked_partition_block_selection_relabel (labels : LabelIso V W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex))
    (left : InvariantPredicate first) (right : InvariantPredicate second)
    (marks : ∀ vertex, right.val (labels.forward vertex) ↔ left.val vertex)
    (partition : EquivariantSaturatedMarkedSinkPartition first left) (block : Quotient partition.val.val) :
    (equivariantPartitionBlockSelection
      ((equivariantMarkedPartitionRelabelLabels labels first second commutes left right marks).forward partition).val
      right ((equivariantMarkedPartitionRelabelLabels labels first second commutes left right marks).forward partition).property).val
        ((unrootedQuotientLabels labels partition.val.val).forward block) ↔
      (equivariantPartitionBlockSelection partition.val left partition.property).val block := by
  induction block using Quotient.inductionOn with
  | h vertex => exact marks vertex

theorem equivariant_saturated_sink_partition_sign_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex))
    (left : InvariantPredicate first) (right : InvariantPredicate second)
    (marks : ∀ vertex, right.val (labels.forward vertex) ↔ left.val vertex)
    (partition : EquivariantSaturatedMarkedSinkPartition first left) :
    equivariantSaturatedSinkPartitionSign source partition =
      equivariantSaturatedSinkPartitionSign target
        ((equivariantMarkedPartitionRelabelLabels labels first second commutes left right marks).forward partition) := by
  apply congrArg AlternatingSign
  exact equivariant_marked_orbit_selection_relabel
    (quotientListing source partition.val.val) (quotientListing target (relabelSetoid labels partition.val.val))
    (unrootedQuotientLabels labels partition.val.val) (equivariantPartitionBlockPermutation partition.val)
    (equivariantPartitionBlockPermutation (relabelEquivariantSetPartition labels first second commutes partition.val))
    (relabeled_partition_blocks_commute labels first second commutes partition.val)
    (equivariantPartitionBlockSelection partition.val left partition.property)
    (equivariantPartitionBlockSelection
      ((equivariantMarkedPartitionRelabelLabels labels first second commutes left right marks).forward partition).val
      right ((equivariantMarkedPartitionRelabelLabels labels first second commutes left right marks).forward partition).property)
    (equivariant_marked_partition_block_selection_relabel labels first second commutes left right marks partition)

end ReducibleFlow.Formal

