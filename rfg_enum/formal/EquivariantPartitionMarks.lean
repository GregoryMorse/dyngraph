module
public import EquivariantReachableHeaderRecurrence
public import MarkedSaturatedPartitions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def equivariantPartitionMarkedVertices {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) : InvariantPredicate permutation :=
  ownerPullbackInvariantPredicate (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition)
    (fun _ => rfl) marked

theorem equivariant_partition_marked_vertices_saturated {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (marked : InvariantPredicate (equivariantPartitionBlockPermutation partition)) :
    PartitionSaturated partition.val (equivariantPartitionMarkedVertices partition marked).val :=
  fun _ _ related => Iff.of_eq (congrArg marked.val (Quotient.sound related))

abbrev EquivariantSaturatedVertexSelection {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :=
  {selected : InvariantPredicate permutation // PartitionSaturated partition.val selected.val}

def equivariantPartitionMarkLabels {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    LabelIso (InvariantPredicate (equivariantPartitionBlockPermutation partition)) (EquivariantSaturatedVertexSelection partition) where
  forward marked := ⟨equivariantPartitionMarkedVertices partition marked, equivariant_partition_marked_vertices_saturated partition marked⟩
  backward data := equivariantPartitionBlockSelection partition data.val data.property
  left_inverse marked := by
    apply Subtype.ext
    funext block
    induction block using Quotient.inductionOn with
    | h v => rfl
  right_inverse data := Subtype.ext (Subtype.ext rfl)

abbrev EquivariantBlockMarkedPartition (permutation : LabelIso V V) :=
  Sigma (fun partition : EquivariantSetPartition permutation => InvariantPredicate (equivariantPartitionBlockPermutation partition))

abbrev EquivariantVertexMarkedPartition (permutation : LabelIso V V) :=
  Sigma (fun selected : InvariantPredicate permutation =>
    {partition : EquivariantSetPartition permutation // PartitionSaturated partition.val selected.val})

def equivariantBlockMarksToVertices (permutation : LabelIso V V) (data : EquivariantBlockMarkedPartition permutation) :
    EquivariantVertexMarkedPartition permutation :=
  ⟨equivariantPartitionMarkedVertices data.fst data.snd, ⟨data.fst, equivariant_partition_marked_vertices_saturated data.fst data.snd⟩⟩

def equivariantVertexMarksToBlocks (permutation : LabelIso V V) (data : EquivariantVertexMarkedPartition permutation) :
    EquivariantBlockMarkedPartition permutation :=
  ⟨data.snd.val, equivariantPartitionBlockSelection data.snd.val data.fst data.snd.property⟩

theorem equivariant_block_vertex_marks_roundtrip (permutation : LabelIso V V) (data : EquivariantBlockMarkedPartition permutation) :
    equivariantVertexMarksToBlocks permutation (equivariantBlockMarksToVertices permutation data) = data := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq ((equivariantPartitionMarkLabels data.fst).left_inverse data.snd)

theorem equivariant_vertex_block_marks_roundtrip (permutation : LabelIso V V) (data : EquivariantVertexMarkedPartition permutation) :
    equivariantBlockMarksToVertices permutation (equivariantVertexMarksToBlocks permutation data) = data := by
  apply sigma_subtype_components_ext
    (fun (selected : InvariantPredicate permutation) (partition : EquivariantSetPartition permutation) =>
      PartitionSaturated partition.val selected.val)
  · have roundtrip := (equivariantPartitionMarkLabels data.snd.val).right_inverse ⟨data.fst, data.snd.property⟩
    have supports := congrArg Subtype.val roundtrip
    exact supports
  · rfl

def equivariantBlockVertexMarkLabels (permutation : LabelIso V V) :
    LabelIso (EquivariantBlockMarkedPartition permutation) (EquivariantVertexMarkedPartition permutation) where
  forward := equivariantBlockMarksToVertices permutation
  backward := equivariantVertexMarksToBlocks permutation
  left_inverse := equivariant_block_vertex_marks_roundtrip permutation
  right_inverse := equivariant_vertex_block_marks_roundtrip permutation

noncomputable def equivariantBlockMarkedPartitionListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (EquivariantBlockMarkedPartition permutation) :=
  sigmaListing (equivariantSetPartitionListing vertices permutation) (fun partition =>
    invariantPredicateListing (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition))

noncomputable def equivariantVertexMarkedPartitionListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (EquivariantVertexMarkedPartition permutation) :=
  sigmaListing (invariantPredicateListing vertices permutation) (fun selected =>
    subtypeListing (equivariantSetPartitionListing vertices permutation) (fun partition => PartitionSaturated partition.val selected.val))

/-- Reindex any signed source/sink mark weight by its saturated vertex
support, preserving all block-cycle dependence in the weight. -/
theorem equivariant_partition_marked_integer_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (weight : EquivariantBlockMarkedPartition permutation → Int) :
    ((equivariantBlockMarkedPartitionListing vertices permutation).elements.map weight).sum =
      ((equivariantVertexMarkedPartitionListing vertices permutation).elements.map
        (fun data => weight (equivariantVertexMarksToBlocks permutation data))).sum :=
  weighted_sum_relabel_integer _ _ (equivariantBlockVertexMarkLabels permutation) weight
    (fun data => weight (equivariantVertexMarksToBlocks permutation data))
    (fun data => congrArg weight (equivariant_block_vertex_marks_roundtrip permutation data).symm)

theorem equivariant_partition_marked_nat_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (weight : EquivariantBlockMarkedPartition permutation → Nat) :
    ((equivariantBlockMarkedPartitionListing vertices permutation).elements.map weight).sum =
      ((equivariantVertexMarkedPartitionListing vertices permutation).elements.map
        (fun data => weight (equivariantVertexMarksToBlocks permutation data))).sum :=
  weighted_sum_relabel _ _ (equivariantBlockVertexMarkLabels permutation) weight
    (fun data => weight (equivariantVertexMarksToBlocks permutation data))
    (fun data => congrArg weight (equivariant_block_vertex_marks_roundtrip permutation data).symm)

end ReducibleFlow.Formal

