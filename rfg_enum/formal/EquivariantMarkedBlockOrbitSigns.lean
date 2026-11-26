module
public import EquivariantMarkedProperSupportRecurrence
public import FiniteMarkedSelection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def markedOrbitSumPredicate (first : LabelIso V V) (second : LabelIso W W)
    (left : InvariantPredicate first) (right : InvariantPredicate second) :
    InvariantPredicate (first.sum second) :=
  ⟨Sum.elim left.val right.val, by
    intro vertex
    cases vertex with
    | inl vertex => exact left.property vertex
    | inr vertex => exact right.property vertex⟩

theorem equivariant_marked_orbit_selection_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex))
    (left : InvariantPredicate first) (right : InvariantPredicate second)
    (marks : ∀ vertex, right.val (labels.forward vertex) ↔ left.val vertex) :
    selectionSize (permutationOrbitListing source first).elements ((invariantPredicateOrbitLabels first).forward left) =
      selectionSize (permutationOrbitListing target second).elements ((invariantPredicateOrbitLabels second).forward right) := by
  apply selection_size_marked_relabel _ _ (equivariantOrbitLabels labels first second commutes)
  intro orbit
  induction orbit using Quotient.inductionOn with
  | h vertex => exact marks vertex

theorem equivariant_marked_orbit_selection_sum (source : FiniteListing V) (target : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W)
    (left : InvariantPredicate first) (right : InvariantPredicate second) :
    selectionSize (permutationOrbitListing (sumListing source target) (first.sum second)).elements
      ((invariantPredicateOrbitLabels (first.sum second)).forward (markedOrbitSumPredicate first second left right)) =
      selectionSize (permutationOrbitListing source first).elements ((invariantPredicateOrbitLabels first).forward left) +
      selectionSize (permutationOrbitListing target second).elements ((invariantPredicateOrbitLabels second).forward right) := by
  have reindex := selection_size_marked_relabel
    (sumListing (permutationOrbitListing source first) (permutationOrbitListing target second))
    (permutationOrbitListing (sumListing source target) (first.sum second)) (sumPermutationOrbitLabels first second)
    (Sum.elim ((invariantPredicateOrbitLabels first).forward left) ((invariantPredicateOrbitLabels second).forward right))
    ((invariantPredicateOrbitLabels (first.sum second)).forward (markedOrbitSumPredicate first second left right)) (by
      intro orbit
      cases orbit with
      | inl orbit => induction orbit using Quotient.inductionOn with | h vertex => exact Iff.rfl
      | inr orbit => induction orbit using Quotient.inductionOn with | h vertex => exact Iff.rfl)
  exact reindex.symm.trans (selection_size_marked_sum _ _ _ _)

theorem equivariant_joined_marked_block_orbit_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked support : InvariantPredicate permutation)
    (left : EquivariantSaturatedMarkedSinkPartition (invariantSubsetPermutation permutation support)
      (invariantPredicateRestriction permutation support marked))
    (right : EquivariantSaturatedMarkedSinkPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
      (invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marked)) :
    selectionSize (equivariantPartitionBlockOrbitListing vertices
      (joinEquivariantMarkedSinkPartitions permutation marked support left right).val).elements
      ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation
        (joinEquivariantMarkedSinkPartitions permutation marked support left right).val)).forward
        (equivariantPartitionBlockSelection (joinEquivariantMarkedSinkPartitions permutation marked support left right).val
          marked (joinEquivariantMarkedSinkPartitions permutation marked support left right).property)) =
      selectionSize (equivariantPartitionBlockOrbitListing (subtypeListing vertices support.val) left.val).elements
        ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation left.val)).forward
          (equivariantPartitionBlockSelection left.val (invariantPredicateRestriction permutation support marked) left.property)) +
      selectionSize (equivariantPartitionBlockOrbitListing (subtypeListing vertices (fun vertex => ¬ support.val vertex)) right.val).elements
        ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation right.val)).forward
          (equivariantPartitionBlockSelection right.val
            (invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marked) right.property)) := by
  let leftBlocks := quotientListing (subtypeListing vertices support.val) left.val.val
  let rightBlocks := quotientListing (subtypeListing vertices (fun vertex => ¬ support.val vertex)) right.val.val
  let leftAction := equivariantPartitionBlockPermutation left.val
  let rightAction := equivariantPartitionBlockPermutation right.val
  let joined := joinEquivariantMarkedSinkPartitions permutation marked support left right
  let leftMarks := equivariantPartitionBlockSelection left.val (invariantPredicateRestriction permutation support marked) left.property
  let rightMarks := equivariantPartitionBlockSelection right.val
    (invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marked) right.property
  let joinedMarks := equivariantPartitionBlockSelection joined.val marked joined.property
  have reindex := equivariant_marked_orbit_selection_relabel (sumListing leftBlocks rightBlocks)
    (quotientListing vertices joined.val.val) (joinedPartitionBlockLabels permutation support left.val right.val)
    (leftAction.sum rightAction) (equivariantPartitionBlockPermutation joined.val)
    (joined_partition_blocks_commute permutation support left.val right.val)
    (markedOrbitSumPredicate leftAction rightAction leftMarks rightMarks) joinedMarks (by
      intro block
      cases block with
      | inl block => induction block using Quotient.inductionOn with | h vertex => exact Iff.rfl
      | inr block => induction block using Quotient.inductionOn with | h vertex => exact Iff.rfl)
  exact reindex.symm.trans (equivariant_marked_orbit_selection_sum leftBlocks rightBlocks leftAction rightAction leftMarks rightMarks)

/-- The sign counts marked block orbits, not marked vertices or all
block orbits. It factors across the independent reached-support pieces. -/
theorem equivariant_joined_marked_sink_partition_sign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked support : InvariantPredicate permutation)
    (left : EquivariantSaturatedMarkedSinkPartition (invariantSubsetPermutation permutation support)
      (invariantPredicateRestriction permutation support marked))
    (right : EquivariantSaturatedMarkedSinkPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
      (invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marked)) :
    equivariantSaturatedSinkPartitionSign vertices (joinEquivariantMarkedSinkPartitions permutation marked support left right) =
      equivariantSaturatedSinkPartitionSign (subtypeListing vertices support.val) left *
        equivariantSaturatedSinkPartitionSign (subtypeListing vertices (fun vertex => ¬ support.val vertex)) right := by
  unfold equivariantSaturatedSinkPartitionSign
  rw [equivariant_joined_marked_block_orbit_count, alternating_sign_add]
  rfl

end ReducibleFlow.Formal

