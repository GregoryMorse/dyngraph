module
public import MarkedBlockDecomposition

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w} {V : Type u}

def omitSumRootForward (iso : LabelIso (Sum Unit A) B) (a : A) :
    {b : B // b ≠ iso.forward (Sum.inl ())} :=
  ⟨iso.forward (.inr a), by
    intro same
    have impossible := label_iso_injective iso same
    cases impossible⟩

def omitSumRootBackward (iso : LabelIso (Sum Unit A) B)
    (b : {b : B // b ≠ iso.forward (Sum.inl ())}) : A :=
  match same : iso.backward b.val with
  | .inl value => False.elim (b.property (by
      cases value
      exact (iso.right_inverse b.val).symm.trans (congrArg iso.forward same)))
  | .inr a => a

theorem omit_sum_root_back (iso : LabelIso (Sum Unit A) B) (a : A) :
    omitSumRootBackward iso (omitSumRootForward iso a) = a := by
  unfold omitSumRootBackward omitSumRootForward
  split
  · rename_i value same
    have impossible := (iso.left_inverse (Sum.inr a)).symm.trans same
    cases impossible
  · rename_i other same
    exact (Sum.inr.inj ((iso.left_inverse (Sum.inr a)).symm.trans same)).symm

theorem omit_sum_root_forward (iso : LabelIso (Sum Unit A) B)
    (b : {b : B // b ≠ iso.forward (Sum.inl ())}) :
    omitSumRootForward iso (omitSumRootBackward iso b) = b := by
  apply Subtype.ext
  unfold omitSumRootBackward
  split
  · rename_i value same
    cases value
    exact False.elim (b.property ((iso.right_inverse b.val).symm.trans (congrArg iso.forward same)))
  · rename_i a same
    exact (congrArg iso.forward same).symm.trans (iso.right_inverse b.val)

def omitSumRootLabels (iso : LabelIso (Sum Unit A) B) :
    LabelIso A {b : B // b ≠ iso.forward (Sum.inl ())} :=
  ⟨omitSumRootForward iso, omitSumRootBackward iso, omit_sum_root_back iso, omit_sum_root_forward iso⟩

theorem joined_marked_block_weight {h a : V} (vertices : FiniteListing V)
    (data : AnchorPartitionData V h a) :
    markedPartitionConeWeight vertices (joinAnchorPartition data) (joinedAnchorRoot data) =
      MarkedRootedConeNumber (blockListing vertices data.fst).elements.length *
        partitionLayerWeight (complementListing vertices data.fst) data.snd.snd *
        FocusUpRootNumber (partitionBlockCount (complementListing vertices data.fst) data.snd.snd) := by
  have markedSize := bijection_listing_length
    (partitionFiberListing vertices (joinAnchorPartition data) (joinedAnchorRoot data))
    (blockListing vertices data.fst)
    (joinedAnchorFiberLabels data).forward (joinedAnchorFiberLabels data).backward
    (joinedAnchorFiberLabels data).left_inverse (joinedAnchorFiberLabels data).right_inverse
  let remaining := partitionRootListing (complementListing vertices data.fst) data.snd.snd
  let others := subtypeListing (partitionRootListing vertices (joinAnchorPartition data))
    (fun c => c ≠ joinedAnchorRoot data)
  have products := weighted_product_relabel remaining others
    (omitSumRootLabels (joinedRootLabels data))
    (fun c => finiteCardinality ⟨rootedConeDataListing
      (partitionFiberListing (complementListing vertices data.fst) data.snd.snd c)
      (partitionFiberRoot data.snd.snd c)⟩)
    (fun c => ConeNumber (partitionFiberListing vertices (joinAnchorPartition data) c.val).elements.length)
    (by
      intro c
      exact (joined_complement_cone_count vertices data c).symm.trans
        (rooted_cone_count_by_size
          (partitionFiberListing vertices (joinAnchorPartition data) (joinedComplementRoot data c))
          (partitionFiberRoot (joinAnchorPartition data) (joinedComplementRoot data c))))
  unfold markedPartitionConeWeight
  rw [markedSize, ← products, joined_partition_root_count]
  change _ = _
  simp only [Nat.add_sub_cancel_left]
  rfl

noncomputable def detachedMarkedPartitionWeight {h : V} (vertices : FiniteListing V)
    (data : DetachedMarkedPartition V h) : Nat :=
  MarkedRootedConeNumber (blockListing vertices data.fst.snd).elements.length *
    partitionLayerWeight (complementListing vertices data.fst.snd) data.snd *
    FocusUpRootNumber (partitionBlockCount (complementListing vertices data.fst.snd) data.snd)

theorem detached_marked_partition_weight {h : V} (vertices : FiniteListing V)
    (data : DetachedMarkedPartition V h) :
    detachedMarkedPartitionWeight vertices data =
      markedPartitionConeWeight vertices (attachMarkedBlock data).fst (attachMarkedBlock data).snd :=
  (joined_marked_block_weight vertices (detachedAnchorData data)).symm

theorem chain_marked_graph_detached_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality (chain_marked_flat_graphs_finite vertices h) =
      ((detachedMarkedPartitionListing vertices h).elements.map
        (detachedMarkedPartitionWeight vertices)).sum := by
  have grouped := weighted_sigma_sum (pointedPartitionListing vertices h) (partitionRootListing vertices)
    (fun data : MarkedPointedPartition V h => markedPartitionConeWeight vertices data.fst data.snd)
  have reindex := weighted_sum_relabel (detachedMarkedPartitionListing vertices h)
    (markedPointedPartitionListing vertices h) markedBlockLabels
    (detachedMarkedPartitionWeight vertices)
    (fun data => markedPartitionConeWeight vertices data.fst data.snd)
    (detached_marked_partition_weight vertices)
  exact (chain_marked_graph_partition_weighted_count vertices h).trans (grouped.symm.trans reindex.symm)

noncomputable def upConeLayerWeight (vertices : FiniteListing V) (h : V) : Nat :=
  ((pointedPartitionListing vertices h).elements.map (fun partition =>
    partitionLayerWeight vertices partition * FocusUpRootNumber (partitionBlockCount vertices partition))).sum

theorem chain_marked_graph_pointed_block_sum (vertices : FiniteListing V) (h : V) :
    finiteCardinality (chain_marked_flat_graphs_finite vertices h) =
      ((pointedSelectedBlockListing vertices h).elements.map (fun block =>
        MarkedRootedConeNumber (blockListing vertices block.snd).elements.length *
          upConeLayerWeight (complementListing vertices block.snd) (complementRoot block.snd))).sum := by
  rw [chain_marked_graph_detached_count]
  have separate := weighted_sigma_sum (pointedSelectedBlockListing vertices h)
    (fun block => pointedPartitionListing (complementListing vertices block.snd) (complementRoot block.snd))
    (detachedMarkedPartitionWeight vertices)
  refine separate.trans (congrArg List.sum (List.map_congr_left (fun block _ => ?_)))
  unfold detachedMarkedPartitionWeight upConeLayerWeight
  rw [congrArg List.sum (List.map_congr_left (fun partition _ =>
    Nat.mul_assoc (MarkedRootedConeNumber (blockListing vertices block.snd).elements.length)
      (partitionLayerWeight (complementListing vertices block.snd) partition)
      (FocusUpRootNumber (partitionBlockCount (complementListing vertices block.snd) partition)))),
    sum_map_mul_left]

end ReducibleFlow.Formal

