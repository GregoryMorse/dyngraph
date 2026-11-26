module
public import EquivariantInventoryRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem equivariant_labels_power (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) (n : Nat) (v : V) :
    labels.forward ((first.power n).forward v) = (second.power n).forward (labels.forward v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [label_power_succ_apply, commutes, ih, label_power_succ_apply]

theorem equivariant_exact_period_iff (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) (period : Nat) (v : V) :
    ExactPermutationPeriod second (labels.forward v) period ↔ ExactPermutationPeriod first v period := by
  constructor
  · intro exactReturn
    refine ⟨exactReturn.1, label_iso_injective labels
      ((equivariant_labels_power labels first second commutes period v).trans exactReturn.2.1), ?_⟩
    intro n positive before returned
    exact exactReturn.2.2 n positive before
      ((equivariant_labels_power labels first second commutes n v).symm.trans (congrArg labels.forward returned))
  · intro exactReturn
    refine ⟨exactReturn.1, (equivariant_labels_power labels first second commutes period v).symm.trans
      (congrArg labels.forward exactReturn.2.1), ?_⟩
    intro n positive before returned
    exact exactReturn.2.2 n positive before (label_iso_injective labels
      ((equivariant_labels_power labels first second commutes n v).trans returned))

section SameUniverse
variable {Z : Type u}

theorem relabeled_partition_single_orbit_iff (labels : LabelIso V Z) (first : LabelIso V V) (second : LabelIso Z Z)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) (anchor : V) :
    PartitionSingleBlockOrbit (relabelEquivariantSetPartition labels first second commutes partition) (labels.forward anchor) ↔
      PartitionSingleBlockOrbit partition anchor := by
  let blockLabels := unrootedQuotientLabels labels partition.val
  let target := relabelEquivariantSetPartition labels first second commutes partition
  have orbitIff := same_permutation_orbit_embedding_iff (equivariantPartitionBlockPermutation partition)
    (equivariantPartitionBlockPermutation target) blockLabels.forward (label_iso_injective blockLabels)
    (relabeled_partition_blocks_commute labels first second commutes partition)
  constructor
  · intro single block
    exact (orbitIff (Quotient.mk partition.val anchor) block).mp (single (blockLabels.forward block))
  · intro single block
    have represented := (orbitIff (Quotient.mk partition.val anchor) (blockLabels.backward block)).mpr
      (single (blockLabels.backward block))
    exact Eq.mp (congrArg (fun b => SamePermutationOrbit (equivariantPartitionBlockPermutation target)
      (blockLabels.forward (Quotient.mk partition.val anchor)) b) (blockLabels.right_inverse block)) represented

theorem relabeled_partition_exact_period_iff (labels : LabelIso V Z) (first : LabelIso V V) (second : LabelIso Z Z)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (partition : EquivariantSetPartition first) (anchor : V) (period : Nat) :
    ExactPermutationPeriod
      (equivariantPartitionBlockPermutation (relabelEquivariantSetPartition labels first second commutes partition))
      (Quotient.mk (relabelSetoid labels partition.val) (labels.forward anchor)) period ↔
    ExactPermutationPeriod (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val anchor) period :=
  equivariant_exact_period_iff (unrootedQuotientLabels labels partition.val)
    (equivariantPartitionBlockPermutation partition)
    (equivariantPartitionBlockPermutation (relabelEquivariantSetPartition labels first second commutes partition))
    (relabeled_partition_blocks_commute labels first second commutes partition) period (Quotient.mk partition.val anchor)

def exactSingleBlockOrbitRelabelLabels (labels : LabelIso V Z) (first : LabelIso V V) (second : LabelIso Z Z)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) (length : Nat) (anchor : V) :
    LabelIso (ExactSingleBlockOrbitPartition first length anchor)
      (ExactSingleBlockOrbitPartition second length (labels.forward anchor)) :=
  restrictedLabelIso (equivariantPartitionRelabelLabels labels first second commutes)
    (fun partition => PartitionSingleBlockOrbit partition anchor ∧
      ExactPermutationPeriod (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val anchor) (length + 1))
    (fun partition => PartitionSingleBlockOrbit partition (labels.forward anchor) ∧
      ExactPermutationPeriod (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val (labels.forward anchor)) (length + 1))
    (fun partition => ⟨fun valid =>
      ⟨(relabeled_partition_single_orbit_iff labels first second commutes partition anchor).mpr valid.1,
        (relabeled_partition_exact_period_iff labels first second commutes partition anchor (length + 1)).mpr valid.2⟩,
      fun valid => ⟨(relabeled_partition_single_orbit_iff labels first second commutes partition anchor).mp valid.1,
        (relabeled_partition_exact_period_iff labels first second commutes partition anchor (length + 1)).mp valid.2⟩⟩)

/-- Exact-period contributions are invariant under a conjugacy taking
the distinguished vertex to the distinguished vertex. -/
theorem exact_single_orbit_number_relabel (source : FiniteListing V) (target : FiniteListing Z)
    (labels : LabelIso V Z) (first : LabelIso V V) (second : LabelIso Z Z)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) (length : Nat) (anchor : V) :
    ExactSingleOrbitDecoratedNumber source first length anchor =
      ExactSingleOrbitDecoratedNumber target second length (labels.forward anchor) := by
  have counted := weighted_sum_relabel (exactSingleBlockOrbitListing source first length anchor)
    (exactSingleBlockOrbitListing target second length (labels.forward anchor))
    (exactSingleBlockOrbitRelabelLabels labels first second commutes length anchor)
    (fun partition => EquivariantPartitionRegionNumber source partition.val)
    (fun partition => EquivariantPartitionRegionNumber target partition.val)
    (fun partition => equivariant_partition_region_number_relabel source target labels first second commutes partition.val)
  exact (exact_single_orbit_decorated_number_sum source first length anchor).trans
    (counted.trans (exact_single_orbit_decorated_number_sum target second length (labels.forward anchor)).symm)

end SameUniverse
end ReducibleFlow.Formal

