module
public import EquivariantPartitionJoining

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def joinedSelectedBlockEmbedding (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) :
    Quotient left.val → Quotient (joinEquivariantPartitions permutation selected left right).val :=
  Quotient.lift (fun v => Quotient.mk _ v.val) (fun a b same => Quotient.sound
    ((joined_equivariant_partition_selected_relation permutation selected left right a b).mpr same))

theorem joined_selected_block_embedding_commutes (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
    (block : Quotient left.val) :
    joinedSelectedBlockEmbedding permutation selected left right
      ((equivariantPartitionBlockPermutation left).forward block) =
        (equivariantPartitionBlockPermutation (joinEquivariantPartitions permutation selected left right)).forward
          (joinedSelectedBlockEmbedding permutation selected left right block) := by
  induction block using Quotient.inductionOn with
  | h v => rfl

abbrev AnchoredInvariantSelection (permutation : LabelIso V V) (anchor : V) :=
  {selected : InvariantPredicate permutation // selected.val anchor}

abbrev SelectedSingleBlockOrbit (permutation : LabelIso V V) (anchor : V)
    (selected : AnchoredInvariantSelection permutation anchor) :=
  {partition : EquivariantSetPartition (invariantSubsetPermutation permutation selected.val) //
    ∀ block : Quotient partition.val,
      SamePermutationOrbit (equivariantPartitionBlockPermutation partition)
        (Quotient.mk partition.val ⟨anchor, selected.property⟩) block}

abbrev EquivariantAnchorOrbitSplit (permutation : LabelIso V V) (anchor : V) :=
  Sigma (fun selected : AnchoredInvariantSelection permutation anchor =>
    SelectedSingleBlockOrbit permutation anchor selected ×
      EquivariantSetPartition (invariantSubsetPermutation permutation
        (complementInvariantPredicate permutation selected.val)))

noncomputable def joinEquivariantAnchorOrbitSplit (permutation : LabelIso V V) (anchor : V)
    (data : EquivariantAnchorOrbitSplit permutation anchor) : EquivariantSetPartition permutation :=
  joinEquivariantPartitions permutation data.fst.val data.snd.fst.val data.snd.snd

theorem joined_single_block_orbit_support (permutation : LabelIso V V) (anchor : V)
    (data : EquivariantAnchorOrbitSplit permutation anchor) (v : V) :
    partitionAnchorOrbitSupport (joinEquivariantAnchorOrbitSplit permutation anchor data) anchor v ↔ data.fst.val.val v := by
  constructor
  · exact partition_anchor_orbit_selected (joinEquivariantAnchorOrbitSplit permutation anchor data) data.fst.val
      (joined_equivariant_partition_saturated permutation data.fst.val data.snd.fst.val data.snd.snd) data.fst.property
  · intro member
    exact same_permutation_orbit_embedding_forward (equivariantPartitionBlockPermutation data.snd.fst.val)
      (equivariantPartitionBlockPermutation (joinEquivariantAnchorOrbitSplit permutation anchor data))
      (joinedSelectedBlockEmbedding permutation data.fst.val data.snd.fst.val data.snd.snd)
      (joined_selected_block_embedding_commutes permutation data.fst.val data.snd.fst.val data.snd.snd)
      (data.snd.fst.property (Quotient.mk data.snd.fst.val.val ⟨v, member⟩))

def splitEquivariantAnchorOrbitPartition (permutation : LabelIso V V) (anchor : V)
    (partition : EquivariantSetPartition permutation) : EquivariantAnchorOrbitSplit permutation anchor :=
  ⟨⟨partitionAnchorInvariantPredicate partition anchor, partition_anchor_orbit_contains_anchor partition anchor⟩,
    ⟨⟨equivariantPartitionRestriction partition (partitionAnchorInvariantPredicate partition anchor),
      anchor_orbit_restriction_single_orbit partition anchor⟩,
    equivariantPartitionRestriction partition
      (complementInvariantPredicate permutation (partitionAnchorInvariantPredicate partition anchor))⟩⟩

theorem join_split_equivariant_anchor_orbit (permutation : LabelIso V V) (anchor : V)
    (partition : EquivariantSetPartition permutation) :
    joinEquivariantAnchorOrbitSplit permutation anchor
      (splitEquivariantAnchorOrbitPartition permutation anchor partition) = partition :=
  join_restrict_anchor_orbit_partition partition anchor

theorem join_equivariant_anchor_orbit_injective (permutation : LabelIso V V) (anchor : V)
    (first second : EquivariantAnchorOrbitSplit permutation anchor)
    (same : joinEquivariantAnchorOrbitSplit permutation anchor first = joinEquivariantAnchorOrbitSplit permutation anchor second) :
    first = second := by
  have selections : first.fst = second.fst := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    apply propext
    rw [← joined_single_block_orbit_support permutation anchor first v,
      ← joined_single_block_orbit_support permutation anchor second v, same]
  rcases first with ⟨firstSelection, firstLeft, firstRight⟩
  rcases second with ⟨secondSelection, secondLeft, secondRight⟩
  cases selections
  have lefts : firstLeft = secondLeft := by
    apply Subtype.ext
    exact (restrict_join_equivariant_partition_left permutation firstSelection.val firstLeft.val firstRight).symm.trans
      ((congrArg (fun partition => equivariantPartitionRestriction partition firstSelection.val) same).trans
        (restrict_join_equivariant_partition_left permutation firstSelection.val secondLeft.val secondRight))
  have rights : firstRight = secondRight :=
    (restrict_join_equivariant_partition_right permutation firstSelection.val firstLeft.val firstRight).symm.trans
      ((congrArg (fun partition => equivariantPartitionRestriction partition
        (complementInvariantPredicate permutation firstSelection.val)) same).trans
        (restrict_join_equivariant_partition_right permutation firstSelection.val secondLeft.val secondRight))
  cases lefts
  cases rights
  rfl

theorem split_join_equivariant_anchor_orbit (permutation : LabelIso V V) (anchor : V)
    (data : EquivariantAnchorOrbitSplit permutation anchor) :
    splitEquivariantAnchorOrbitPartition permutation anchor (joinEquivariantAnchorOrbitSplit permutation anchor data) = data :=
  join_equivariant_anchor_orbit_injective permutation anchor _ _ (join_split_equivariant_anchor_orbit permutation anchor _)

noncomputable def equivariantAnchorOrbitSplitLabels (permutation : LabelIso V V) (anchor : V) :
    LabelIso (EquivariantSetPartition permutation) (EquivariantAnchorOrbitSplit permutation anchor) where
  forward := splitEquivariantAnchorOrbitPartition permutation anchor
  backward := joinEquivariantAnchorOrbitSplit permutation anchor
  left_inverse := join_split_equivariant_anchor_orbit permutation anchor
  right_inverse := split_join_equivariant_anchor_orbit permutation anchor

end ReducibleFlow.Formal

