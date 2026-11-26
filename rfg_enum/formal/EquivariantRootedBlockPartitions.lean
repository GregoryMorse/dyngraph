module
public import EquivariantRootedFixedRootFactorization

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EquivariantRootedBlock (permutation : LabelIso V V) (h : V) :=
  {block : UnrootedAnchorBlock V h // ∀ v, block.val v ↔ block.val (permutation.forward v)}

noncomputable def equivariantRootedBlockListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) : FiniteListing (EquivariantRootedBlock permutation h) :=
  subtypeListing (unrootedAnchorBlockListing vertices h) _

def rootedBlockComplementPermutation (permutation : LabelIso V V) {h : V}
    (block : EquivariantRootedBlock permutation h) :
    LabelIso (AnchorSetoidComplement block.val) (AnchorSetoidComplement block.val) :=
  invariantSubsetPermutation permutation (complementInvariantPredicate permutation ⟨block.val.val, block.property⟩)

def rootedBlockPoolPermutation (permutation : LabelIso V V) {h : V}
    (block : EquivariantRootedBlock permutation h) :
    LabelIso {v : V // block.val.val v} {v : V // block.val.val v} :=
  invariantSubsetPermutation permutation ⟨block.val.val, block.property⟩

abbrev EquivariantRootedBlockPartitions (permutation : LabelIso V V) (h : V) :=
  Sigma (fun block : EquivariantRootedBlock permutation h =>
    EquivariantPointedPartition (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) none)

noncomputable def equivariantRootedBlockPartitionListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) : FiniteListing (EquivariantRootedBlockPartitions permutation h) :=
  sigmaListing (equivariantRootedBlockListing vertices permutation h) (fun block =>
    equivariantPointedPartitionListing (optionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))
      (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) none)

theorem ordinary_pointed_owner_covariance (permutation : LabelIso V V)
    (partition : EquivariantPointedPartition (protectedOptionLabels permutation) none) (v : V) :
    ordinaryPointedOwner partition.val (permutation.forward v) =
      permutation.forward (ordinaryPointedOwner partition.val v) := by
  have same := partition.property (some v)
  change partition.val.owner (some (permutation.forward v)) =
    (protectedOptionLabels permutation).forward (partition.val.owner (some v)) at same
  rw [ordinary_pointed_owner_some, ordinary_pointed_owner_some] at same
  exact Option.some.inj same

noncomputable def equivariantRootedSplitToBlockPartitions (permutation : LabelIso V V) {h : V}
    (data : EquivariantRootedSplitPartition permutation h) : EquivariantRootedBlockPartitions permutation h :=
  ⟨⟨data.val.fst, equivariantRootedSplitBlockInvariant permutation data⟩,
    rootedSplitPointedPartition permutation data.val (equivariantRootedSplitBlockInvariant permutation data)
      (equivariant_rooted_split_outside_covariance permutation data)⟩

def equivariantRootedBlockPartitionsToSplit (permutation : LabelIso V V) {h : V}
    (data : EquivariantRootedBlockPartitions permutation h) : EquivariantRootedSplitPartition permutation h :=
  ⟨⟨data.fst.val, data.snd.val⟩,
    data.fst.property, ordinary_pointed_owner_covariance (rootedBlockComplementPermutation permutation data.fst) data.snd⟩

theorem equivariant_rooted_block_partitions_join_split (permutation : LabelIso V V) {h : V}
    (data : EquivariantRootedSplitPartition permutation h) :
    equivariantRootedBlockPartitionsToSplit permutation (equivariantRootedSplitToBlockPartitions permutation data) = data := by
  rcases data with ⟨⟨block, partition⟩, invariant⟩
  rfl

theorem equivariant_rooted_block_partitions_split_join (permutation : LabelIso V V) {h : V}
    (data : EquivariantRootedBlockPartitions permutation h) :
    equivariantRootedSplitToBlockPartitions permutation (equivariantRootedBlockPartitionsToSplit permutation data) = data := by
  rcases data with ⟨⟨block, invariant⟩, ⟨partition, commutes⟩⟩
  rfl

noncomputable def equivariantRootedBlockPartitionLabels (permutation : LabelIso V V) (h : V) :
    LabelIso (EquivariantRootedSplitPartition permutation h) (EquivariantRootedBlockPartitions permutation h) :=
  ⟨equivariantRootedSplitToBlockPartitions permutation, equivariantRootedBlockPartitionsToSplit permutation,
    equivariant_rooted_block_partitions_join_split permutation, equivariant_rooted_block_partitions_split_join permutation⟩

theorem equivariant_rooted_block_partition_weighted_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (weight : EquivariantRootedSplitPartition permutation h → Nat) :
    ((equivariantRootedSplitPartitionListing vertices permutation h).elements.map weight).sum =
      ((equivariantRootedBlockPartitionListing vertices permutation h).elements.map (fun data =>
        weight (equivariantRootedBlockPartitionsToSplit permutation data))).sum :=
  weighted_sum_relabel _ _ (equivariantRootedBlockPartitionLabels permutation h) _ _
    (fun data => congrArg weight (equivariant_rooted_block_partitions_join_split permutation data).symm)

end ReducibleFlow.Formal

