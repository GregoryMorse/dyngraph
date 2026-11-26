module
public import EquivariantDoublySaturatedPartitionSplitting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EquivariantFixedMarkedBlockSupport (permutation : LabelIso V V) (marked : InvariantPredicate permutation) :=
  Sigma (fun partition : EquivariantSaturatedMarkedSinkPartition permutation marked =>
    InvariantPredicate (equivariantPartitionBlockPermutation partition.val))

abbrev EquivariantFixedMarkedVertexSupport (permutation : LabelIso V V) (marked : InvariantPredicate permutation) :=
  Sigma (fun support : InvariantPredicate permutation => EquivariantDoublySaturatedPartition permutation marked support)

def equivariantFixedMarkedBlockSupportToVertices (permutation : LabelIso V V) (marked : InvariantPredicate permutation)
    (data : EquivariantFixedMarkedBlockSupport permutation marked) : EquivariantFixedMarkedVertexSupport permutation marked :=
  ⟨equivariantPartitionMarkedVertices data.fst.val data.snd,
    ⟨data.fst, equivariant_partition_marked_vertices_saturated data.fst.val data.snd⟩⟩

def equivariantFixedMarkedVertexSupportToBlocks (permutation : LabelIso V V) (marked : InvariantPredicate permutation)
    (data : EquivariantFixedMarkedVertexSupport permutation marked) : EquivariantFixedMarkedBlockSupport permutation marked :=
  ⟨data.snd.val, equivariantPartitionBlockSelection data.snd.val.val data.fst data.snd.property⟩

theorem equivariant_fixed_marked_block_vertex_support_roundtrip (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (data : EquivariantFixedMarkedBlockSupport permutation marked) :
    equivariantFixedMarkedVertexSupportToBlocks permutation marked
      (equivariantFixedMarkedBlockSupportToVertices permutation marked data) = data := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq ((equivariantPartitionMarkLabels data.fst.val).left_inverse data.snd)

theorem equivariant_fixed_marked_vertex_block_support_roundtrip (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (data : EquivariantFixedMarkedVertexSupport permutation marked) :
    equivariantFixedMarkedBlockSupportToVertices permutation marked
      (equivariantFixedMarkedVertexSupportToBlocks permutation marked data) = data := by
  apply Sigma.ext
  · exact Subtype.ext rfl
  · exact heq_of_eq (Subtype.ext rfl)

def equivariantFixedMarkedSupportLabels (permutation : LabelIso V V) (marked : InvariantPredicate permutation) :
    LabelIso (EquivariantFixedMarkedBlockSupport permutation marked) (EquivariantFixedMarkedVertexSupport permutation marked) where
  forward := equivariantFixedMarkedBlockSupportToVertices permutation marked
  backward := equivariantFixedMarkedVertexSupportToBlocks permutation marked
  left_inverse := equivariant_fixed_marked_block_vertex_support_roundtrip permutation marked
  right_inverse := equivariant_fixed_marked_vertex_block_support_roundtrip permutation marked

noncomputable def equivariantFixedMarkedBlockSupportListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked : InvariantPredicate permutation) :
    FiniteListing (EquivariantFixedMarkedBlockSupport permutation marked) :=
  sigmaListing (equivariantSaturatedMarkedSinkPartitionListing vertices permutation marked)
    (fun partition => invariantPredicateListing (quotientListing vertices partition.val.val)
      (equivariantPartitionBlockPermutation partition.val))

noncomputable def equivariantFixedMarkedVertexSupportListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked : InvariantPredicate permutation) :
    FiniteListing (EquivariantFixedMarkedVertexSupport permutation marked) :=
  sigmaListing (invariantPredicateListing vertices permutation)
    (equivariantDoublySaturatedPartitionListing vertices permutation marked)

abbrev EquivariantFixedMarkedSplitSupport (permutation : LabelIso V V) (marked : InvariantPredicate permutation) :=
  Sigma (fun support : InvariantPredicate permutation =>
    EquivariantSaturatedMarkedSinkPartition (invariantSubsetPermutation permutation support)
        (invariantPredicateRestriction permutation support marked) ×
      EquivariantSaturatedMarkedSinkPartition
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
        (invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marked))

noncomputable def equivariantFixedMarkedVertexSupportSplitLabels (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) :
    LabelIso (EquivariantFixedMarkedVertexSupport permutation marked) (EquivariantFixedMarkedSplitSupport permutation marked) where
  forward data := ⟨data.fst, (equivariantDoublySaturatedPartitionLabels permutation marked data.fst).forward data.snd⟩
  backward data := ⟨data.fst, (equivariantDoublySaturatedPartitionLabels permutation marked data.fst).backward data.snd⟩
  left_inverse data := by
    apply Sigma.ext
    · rfl
    · exact heq_of_eq ((equivariantDoublySaturatedPartitionLabels permutation marked data.fst).left_inverse data.snd)
  right_inverse data := by
    apply Sigma.ext
    · rfl
    · exact heq_of_eq ((equivariantDoublySaturatedPartitionLabels permutation marked data.fst).right_inverse data.snd)

noncomputable def equivariantFixedMarkedBlockSupportSplitLabels (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) :
    LabelIso (EquivariantFixedMarkedBlockSupport permutation marked) (EquivariantFixedMarkedSplitSupport permutation marked) :=
  (equivariantFixedMarkedSupportLabels permutation marked).trans
    (equivariantFixedMarkedVertexSupportSplitLabels permutation marked)

noncomputable def equivariantFixedMarkedSplitSupportListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked : InvariantPredicate permutation) :
    FiniteListing (EquivariantFixedMarkedSplitSupport permutation marked) :=
  sigmaListing (invariantPredicateListing vertices permutation)
    (equivariantSplitMarkedSinkPartitionListing vertices permutation marked)

theorem equivariant_fixed_marked_support_integer_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked : InvariantPredicate permutation)
    (weight : EquivariantFixedMarkedBlockSupport permutation marked → Int) :
    ((equivariantFixedMarkedBlockSupportListing vertices permutation marked).elements.map weight).sum =
      ((equivariantFixedMarkedVertexSupportListing vertices permutation marked).elements.map
        (fun data => weight ((equivariantFixedMarkedSupportLabels permutation marked).backward data))).sum :=
  weighted_sum_relabel_integer _ _ (equivariantFixedMarkedSupportLabels permutation marked) weight
    (fun data => weight ((equivariantFixedMarkedSupportLabels permutation marked).backward data))
    (fun data => congrArg weight ((equivariantFixedMarkedSupportLabels permutation marked).left_inverse data).symm)

/-- Reindexing by the reached support produces two smaller partitions,
each with its own correctly restricted fixed marked support. -/
theorem equivariant_fixed_marked_split_support_integer_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked : InvariantPredicate permutation)
    (weight : EquivariantFixedMarkedBlockSupport permutation marked → Int) :
    ((equivariantFixedMarkedBlockSupportListing vertices permutation marked).elements.map weight).sum =
      ((equivariantFixedMarkedSplitSupportListing vertices permutation marked).elements.map
        (fun data => weight ((equivariantFixedMarkedBlockSupportSplitLabels permutation marked).backward data))).sum :=
  weighted_sum_relabel_integer _ _ (equivariantFixedMarkedBlockSupportSplitLabels permutation marked) weight
    (fun data => weight ((equivariantFixedMarkedBlockSupportSplitLabels permutation marked).backward data))
    (fun data => congrArg weight ((equivariantFixedMarkedBlockSupportSplitLabels permutation marked).left_inverse data).symm)

end ReducibleFlow.Formal

