module
public import EquivariantPartitionMarks

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EquivariantMarkedPartitionSplit (permutation : LabelIso V V) :=
  Sigma (fun selected : InvariantPredicate permutation =>
    EquivariantSetPartition (invariantSubsetPermutation permutation selected) ×
      EquivariantSetPartition (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))

def splitEquivariantVertexMarkedPartition (permutation : LabelIso V V) (data : EquivariantVertexMarkedPartition permutation) :
    EquivariantMarkedPartitionSplit permutation :=
  ⟨data.fst, equivariantPartitionRestriction data.snd.val data.fst,
    equivariantPartitionRestriction data.snd.val (complementInvariantPredicate permutation data.fst)⟩

noncomputable def joinEquivariantMarkedPartitionSplit (permutation : LabelIso V V) (data : EquivariantMarkedPartitionSplit permutation) :
    EquivariantVertexMarkedPartition permutation :=
  ⟨data.fst, ⟨joinEquivariantPartitions permutation data.fst data.snd.fst data.snd.snd,
    joined_equivariant_partition_saturated permutation data.fst data.snd.fst data.snd.snd⟩⟩

theorem equivariant_marked_partition_join_split (permutation : LabelIso V V) (data : EquivariantVertexMarkedPartition permutation) :
    joinEquivariantMarkedPartitionSplit permutation (splitEquivariantVertexMarkedPartition permutation data) = data := by
  apply sigma_subtype_components_ext
    (fun (selected : InvariantPredicate permutation) (partition : EquivariantSetPartition permutation) =>
      PartitionSaturated partition.val selected.val)
  · rfl
  · exact join_restrict_saturated_equivariant_partition data.snd.val data.fst data.snd.property

theorem equivariant_marked_partition_split_join (permutation : LabelIso V V) (data : EquivariantMarkedPartitionSplit permutation) :
    splitEquivariantVertexMarkedPartition permutation (joinEquivariantMarkedPartitionSplit permutation data) = data := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (Prod.ext
      (restrict_join_equivariant_partition_left permutation data.fst data.snd.fst data.snd.snd)
      (restrict_join_equivariant_partition_right permutation data.fst data.snd.fst data.snd.snd))

noncomputable def equivariantMarkedPartitionSplitLabels (permutation : LabelIso V V) :
    LabelIso (EquivariantVertexMarkedPartition permutation) (EquivariantMarkedPartitionSplit permutation) where
  forward := splitEquivariantVertexMarkedPartition permutation
  backward := joinEquivariantMarkedPartitionSplit permutation
  left_inverse := equivariant_marked_partition_join_split permutation
  right_inverse := equivariant_marked_partition_split_join permutation

noncomputable def equivariantBlockMarkedPartitionSplitLabels (permutation : LabelIso V V) :
    LabelIso (EquivariantBlockMarkedPartition permutation) (EquivariantMarkedPartitionSplit permutation) :=
  (equivariantBlockVertexMarkLabels permutation).trans (equivariantMarkedPartitionSplitLabels permutation)

noncomputable def equivariantMarkedPartitionSplitListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (EquivariantMarkedPartitionSplit permutation) :=
  sigmaListing (invariantPredicateListing vertices permutation) (fun selected =>
    productListing (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))))

theorem equivariant_block_marked_split_integer_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (weight : EquivariantBlockMarkedPartition permutation → Int) :
    ((equivariantBlockMarkedPartitionListing vertices permutation).elements.map weight).sum =
      ((equivariantMarkedPartitionSplitListing vertices permutation).elements.map
        (fun data => weight ((equivariantBlockMarkedPartitionSplitLabels permutation).backward data))).sum :=
  weighted_sum_relabel_integer _ _ (equivariantBlockMarkedPartitionSplitLabels permutation) weight
    (fun data => weight ((equivariantBlockMarkedPartitionSplitLabels permutation).backward data))
    (fun data => congrArg weight ((equivariantBlockMarkedPartitionSplitLabels permutation).left_inverse data).symm)

theorem equivariant_block_marked_split_nat_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (weight : EquivariantBlockMarkedPartition permutation → Nat) :
    ((equivariantBlockMarkedPartitionListing vertices permutation).elements.map weight).sum =
      ((equivariantMarkedPartitionSplitListing vertices permutation).elements.map
        (fun data => weight ((equivariantBlockMarkedPartitionSplitLabels permutation).backward data))).sum :=
  weighted_sum_relabel _ _ (equivariantBlockMarkedPartitionSplitLabels permutation) weight
    (fun data => weight ((equivariantBlockMarkedPartitionSplitLabels permutation).backward data))
    (fun data => congrArg weight ((equivariantBlockMarkedPartitionSplitLabels permutation).left_inverse data).symm)

noncomputable def equivariantSaturatedPartitionRestrictionLabels (permutation : LabelIso V V) (selected : InvariantPredicate permutation) :
    LabelIso {partition : EquivariantSetPartition permutation // PartitionSaturated partition.val selected.val}
      (EquivariantSetPartition (invariantSubsetPermutation permutation selected) ×
        EquivariantSetPartition (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) where
  forward data := (equivariantPartitionRestriction data.val selected,
    equivariantPartitionRestriction data.val (complementInvariantPredicate permutation selected))
  backward parts := ⟨joinEquivariantPartitions permutation selected parts.fst parts.snd,
    joined_equivariant_partition_saturated permutation selected parts.fst parts.snd⟩
  left_inverse data := Subtype.ext (join_restrict_saturated_equivariant_partition data.val selected data.property)
  right_inverse parts := Prod.ext (restrict_join_equivariant_partition_left permutation selected parts.fst parts.snd)
    (restrict_join_equivariant_partition_right permutation selected parts.fst parts.snd)

theorem equivariant_saturated_partition_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) :
    finiteCardinality ⟨subtypeListing (equivariantSetPartitionListing vertices permutation)
      (fun partition => PartitionSaturated partition.val selected.val)⟩ =
      finiteCardinality ⟨equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected)⟩ *
      finiteCardinality ⟨equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))⟩ := by
  let left := equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected)
  let right := equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
  let labels := equivariantSaturatedPartitionRestrictionLabels permutation selected
  exact (cardinality_bijection _ ⟨productListing left right⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (cardinality_product ⟨left⟩ ⟨right⟩ _)

end ReducibleFlow.Formal

