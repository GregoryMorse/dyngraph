module
public import EquivariantMarkedProperInventoryFactorization
public import EquivariantMarkedPartitionSplitting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EquivariantDoublySaturatedPartition (permutation : LabelIso V V)
    (marked support : InvariantPredicate permutation) :=
  {partition : EquivariantSaturatedMarkedSinkPartition permutation marked //
    PartitionSaturated partition.val.val support.val}

def restrictEquivariantMarkedSinkPartition {permutation : LabelIso V V}
    {marked : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation marked)
    (support : InvariantPredicate permutation) :
    EquivariantSaturatedMarkedSinkPartition (invariantSubsetPermutation permutation support)
      (invariantPredicateRestriction permutation support marked) :=
  ⟨equivariantPartitionRestriction partition.val support,
    fun a b related => partition.property a.val b.val related⟩

noncomputable def joinEquivariantMarkedSinkPartitions (permutation : LabelIso V V)
    (marked support : InvariantPredicate permutation)
    (left : EquivariantSaturatedMarkedSinkPartition (invariantSubsetPermutation permutation support)
      (invariantPredicateRestriction permutation support marked))
    (right : EquivariantSaturatedMarkedSinkPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
      (invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marked)) :
    EquivariantSaturatedMarkedSinkPartition permutation marked := by
  classical
  let joined := joinEquivariantPartitions permutation support left.val right.val
  refine ⟨joined, ?_⟩
  intro a b related
  have separated := joined_equivariant_partition_saturated permutation support left.val right.val a b related
  by_cases present : support.val a
  · have next := separated.mp present
    exact left.property ⟨a, present⟩ ⟨b, next⟩
      ((joined_equivariant_partition_selected_relation permutation support left.val right.val _ _).mp related)
  · have next : ¬ support.val b := fun found => present (separated.mpr found)
    exact right.property ⟨a, present⟩ ⟨b, next⟩
      ((joined_equivariant_partition_complement_relation permutation support left.val right.val _ _).mp related)

noncomputable def equivariantDoublySaturatedPartitionLabels (permutation : LabelIso V V)
    (marked support : InvariantPredicate permutation) :
    LabelIso (EquivariantDoublySaturatedPartition permutation marked support)
      (EquivariantSaturatedMarkedSinkPartition (invariantSubsetPermutation permutation support)
          (invariantPredicateRestriction permutation support marked) ×
        EquivariantSaturatedMarkedSinkPartition
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
          (invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marked)) where
  forward partition := (restrictEquivariantMarkedSinkPartition partition.val support,
    restrictEquivariantMarkedSinkPartition partition.val (complementInvariantPredicate permutation support))
  backward parts := ⟨joinEquivariantMarkedSinkPartitions permutation marked support parts.fst parts.snd,
    joined_equivariant_partition_saturated permutation support parts.fst.val parts.snd.val⟩
  left_inverse partition := Subtype.ext (Subtype.ext
    (join_restrict_saturated_equivariant_partition partition.val.val support partition.property))
  right_inverse parts := Prod.ext
    (Subtype.ext (restrict_join_equivariant_partition_left permutation support parts.fst.val parts.snd.val))
    (Subtype.ext (restrict_join_equivariant_partition_right permutation support parts.fst.val parts.snd.val))

noncomputable def equivariantDoublySaturatedPartitionListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked support : InvariantPredicate permutation) :
    FiniteListing (EquivariantDoublySaturatedPartition permutation marked support) :=
  subtypeListing (equivariantSaturatedMarkedSinkPartitionListing vertices permutation marked)
    (fun partition => PartitionSaturated partition.val.val support.val)

noncomputable def equivariantSplitMarkedSinkPartitionListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked support : InvariantPredicate permutation) :
    FiniteListing (EquivariantSaturatedMarkedSinkPartition (invariantSubsetPermutation permutation support)
        (invariantPredicateRestriction permutation support marked) ×
      EquivariantSaturatedMarkedSinkPartition
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
        (invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marked)) :=
  productListing
    (equivariantSaturatedMarkedSinkPartitionListing (subtypeListing vertices support.val)
      (invariantSubsetPermutation permutation support) (invariantPredicateRestriction permutation support marked))
    (equivariantSaturatedMarkedSinkPartitionListing (subtypeListing vertices (fun v => ¬ support.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
      (invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marked))

theorem equivariant_doubly_saturated_partition_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked support : InvariantPredicate permutation) :
    finiteCardinality ⟨equivariantDoublySaturatedPartitionListing vertices permutation marked support⟩ =
      finiteCardinality ⟨equivariantSaturatedMarkedSinkPartitionListing (subtypeListing vertices support.val)
        (invariantSubsetPermutation permutation support) (invariantPredicateRestriction permutation support marked)⟩ *
      finiteCardinality ⟨equivariantSaturatedMarkedSinkPartitionListing (subtypeListing vertices (fun v => ¬ support.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
        (invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marked)⟩ := by
  let labels := equivariantDoublySaturatedPartitionLabels permutation marked support
  have counted := cardinality_bijection
    ⟨equivariantDoublySaturatedPartitionListing vertices permutation marked support⟩
    ⟨equivariantSplitMarkedSinkPartitionListing vertices permutation marked support⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans (cardinality_product _ _ _)

/-- A reached-support split does not discard the separate fixed marked
support: both restricted partitions remain saturated for its restriction. -/
theorem equivariant_doubly_saturated_partition_integer_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked support : InvariantPredicate permutation)
    (weight : EquivariantDoublySaturatedPartition permutation marked support → Int) :
    ((equivariantDoublySaturatedPartitionListing vertices permutation marked support).elements.map weight).sum =
      ((equivariantSplitMarkedSinkPartitionListing vertices permutation marked support).elements.map
        (fun parts => weight ((equivariantDoublySaturatedPartitionLabels permutation marked support).backward parts))).sum :=
  weighted_sum_relabel_integer _ _ (equivariantDoublySaturatedPartitionLabels permutation marked support) weight
    (fun parts => weight ((equivariantDoublySaturatedPartitionLabels permutation marked support).backward parts))
    (fun partition => congrArg weight ((equivariantDoublySaturatedPartitionLabels permutation marked support).left_inverse partition).symm)

end ReducibleFlow.Formal

