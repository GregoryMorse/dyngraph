module
public import StrongSetAtomTransport
public import RestrictedPartitionRegionTransport

@[expose] public section

/-! Actual strong graph atoms split over a saturated invariant vertex set.
The labels retain every block graph and every physical covariance condition. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev StrongSetSelectedSection {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) (loops : Bool) :=
  EquivariantSection
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
      (equivariantPartitionBlockSelection partition selected saturated))
    (fun C => StrongSetAtom (PartitionBlock partition.val C.val) loops)
    (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
      (equivariantPartitionBlockSelection partition selected saturated)
      (fun C => StrongSetAtom (PartitionBlock partition.val C) loops)
      (strongSetAtomStep partition loops))

theorem strong_set_restricted_steps_commute {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) (loops : Bool)
    (C : Quotient (restrictSetPartition partition.val selected.val))
    (atom : StrongSetAtom (PartitionBlock (restrictSetPartition partition.val selected.val) C) loops) :
    reindexedSectionStep (restrictedPartitionBlockLabels partition selected saturated)
      (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected))
      (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated))
      (restricted_partition_block_labels_commutes partition selected saturated)
      (fun C => StrongSetAtom (PartitionBlock partition.val C.val) loops)
      (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated)
        (fun C => StrongSetAtom (PartitionBlock partition.val C) loops)
        (strongSetAtomStep partition loops)) C
      ((strongSetAtomTransportLabels
        (restrictedPartitionFiberLabels partition selected saturated C) loops).forward atom) =
    (strongSetAtomTransportLabels (restrictedPartitionFiberLabels partition selected saturated
      ((equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected)).forward C)) loops).forward
      (strongSetAtomStep (equivariantPartitionRestriction partition selected) loops C atom) := by
  revert atom
  induction C using Quotient.inductionOn with
  | h v =>
    intro atom
    change strongSetTransportAtom (equivariantPartitionFiberStep partition (Quotient.mk partition.val v.val))
      (strongSetTransportAtom (restrictedPartitionFiberLabels partition selected saturated (Quotient.mk _ v)) atom) =
      strongSetTransportAtom (restrictedPartitionFiberLabels partition selected saturated
        (Quotient.mk _ ((invariantSubsetPermutation permutation selected).forward v)))
        (strongSetTransportAtom (equivariantPartitionFiberStep (equivariantPartitionRestriction partition selected)
          (Quotient.mk _ v)) atom)
    exact Subtype.ext rfl

noncomputable def strongSetRestrictedSectionLabels {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) (loops : Bool) :
    LabelIso (StrongSetAtomSection (equivariantPartitionRestriction partition selected) loops)
      (StrongSetSelectedSection partition selected saturated loops) :=
  (equivariantSectionFiberLabels
    (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected))
    (fun C => StrongSetAtom (PartitionBlock (restrictSetPartition partition.val selected.val) C) loops)
    (fun C => StrongSetAtom (PartitionBlock partition.val
      (restrictedPartitionBlockEmbedding partition.val selected.val C)) loops)
    (strongSetAtomStep (equivariantPartitionRestriction partition selected) loops)
    (reindexedSectionStep (restrictedPartitionBlockLabels partition selected saturated) _ _
      (restricted_partition_block_labels_commutes partition selected saturated)
      (fun C => StrongSetAtom (PartitionBlock partition.val C.val) loops)
      (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated)
        (fun C => StrongSetAtom (PartitionBlock partition.val C) loops)
        (strongSetAtomStep partition loops)))
    (fun C => strongSetAtomTransportLabels (restrictedPartitionFiberLabels partition selected saturated C) loops)
    (strong_set_restricted_steps_commute partition selected saturated loops)).trans
      (equivariantSectionReindexLabels (restrictedPartitionBlockLabels partition selected saturated) _ _
        (restricted_partition_block_labels_commutes partition selected saturated)
        (fun C => StrongSetAtom (PartitionBlock partition.val C.val) loops)
        (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
          (equivariantPartitionBlockSelection partition selected saturated)
          (fun C => StrongSetAtom (PartitionBlock partition.val C) loops)
          (strongSetAtomStep partition loops))).symm

noncomputable def strongSetRestrictedSectionSplitLabels {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) (loops : Bool) :
    LabelIso (StrongSetAtomSection partition loops)
      (StrongSetAtomSection (equivariantPartitionRestriction partition selected) loops ×
        StrongSetAtomSection (equivariantPartitionRestriction partition
          (complementInvariantPredicate permutation selected)) loops) := by
  let selection := equivariantPartitionBlockSelection partition selected saturated
  let split := equivariantSectionSplitLabels (equivariantPartitionBlockPermutation partition) selection
    (fun C => StrongSetAtom (PartitionBlock partition.val C) loops) (strongSetAtomStep partition loops)
  let left := (strongSetRestrictedSectionLabels partition selected saturated loops).symm
  have right : LabelIso
      (EquivariantSection
        (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
          (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) selection))
        (fun C => StrongSetAtom (PartitionBlock partition.val C.val) loops)
        (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
          (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) selection)
          (fun C => StrongSetAtom (PartitionBlock partition.val C) loops) (strongSetAtomStep partition loops)))
      (StrongSetAtomSection (equivariantPartitionRestriction partition
        (complementInvariantPredicate permutation selected)) loops) := by
    have labels := (strongSetRestrictedSectionLabels partition
      (complementInvariantPredicate permutation selected)
      (complementPartitionSaturated partition.val selected.val saturated) loops).symm
    unfold StrongSetSelectedSection at labels
    rw [equivariant_partition_block_selection_complement] at labels
    exact labels
  exact split.trans {
    forward pair := (left.forward pair.fst, right.forward pair.snd)
    backward pair := (left.backward pair.fst, right.backward pair.snd)
    left_inverse pair := Prod.ext (left.left_inverse pair.fst) (right.left_inverse pair.snd)
    right_inverse pair := Prod.ext (left.right_inverse pair.fst) (right.right_inverse pair.snd) }

noncomputable def strongSetCovariantSplitLabels {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) (loops : Bool) :
    LabelIso (StrongSetCovariantAtoms partition loops)
      (StrongSetCovariantAtoms (equivariantPartitionRestriction partition selected) loops ×
        StrongSetCovariantAtoms (equivariantPartitionRestriction partition
          (complementInvariantPredicate permutation selected)) loops) := by
  let left := (strongSetSectionLabels (equivariantPartitionRestriction partition selected) loops).symm
  let right := (strongSetSectionLabels (equivariantPartitionRestriction partition
    (complementInvariantPredicate permutation selected)) loops).symm
  exact (strongSetSectionLabels partition loops).trans
    ((strongSetRestrictedSectionSplitLabels partition selected saturated loops).trans {
      forward pair := (left.forward pair.fst, right.forward pair.snd)
      backward pair := (left.backward pair.fst, right.backward pair.snd)
      left_inverse pair := Prod.ext (left.left_inverse pair.fst) (right.left_inverse pair.snd)
      right_inverse pair := Prod.ext (left.right_inverse pair.fst) (right.right_inverse pair.snd) })

theorem strong_set_covariant_saturated_product (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (loops : Bool) :
    finiteCardinality ⟨strongSetCovariantAtomsListing vertices loops partition⟩ =
      finiteCardinality ⟨strongSetCovariantAtomsListing (subtypeListing vertices selected.val) loops
        (equivariantPartitionRestriction partition selected)⟩ *
      finiteCardinality ⟨strongSetCovariantAtomsListing (subtypeListing vertices (fun v => ¬ selected.val v)) loops
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))⟩ := by
  let left := strongSetCovariantAtomsListing (subtypeListing vertices selected.val) loops
    (equivariantPartitionRestriction partition selected)
  let right := strongSetCovariantAtomsListing (subtypeListing vertices (fun v => ¬ selected.val v)) loops
    (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))
  let labels := strongSetCovariantSplitLabels partition selected saturated loops
  exact (cardinality_bijection _ ⟨productListing left right⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse).trans (cardinality_product ⟨left⟩ ⟨right⟩ _)

end ReducibleFlow.Formal

