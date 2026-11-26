module
public import AnchoredPartitionFibers
public import WeightedPartitionCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def anchoredBlockListing (listing : FiniteListing V) (h a : V) :
    FiniteListing (AnchoredBlock V h a) :=
  subtypeListing (predicateListing listing.elements listing.complete) _

noncomputable def anchorPartitionListing (listing : FiniteListing V) (h a : V) :
    FiniteListing (AnchorPartitionData V h a) :=
  sigmaListing (anchoredBlockListing listing h a) (fun block =>
    productListing (blockListing listing block)
      (pointedPartitionListing (complementListing listing block) (complementRoot block)))

noncomputable def anchorPartitionLabels {h a : V} (different : a ≠ h) :
    LabelIso (AnchorPartitionData V h a) (PointedPartition V h) where
  forward := joinAnchorPartition
  backward := fun partition => splitAnchorPartition partition different
  left_inverse := fun data => split_join_anchor_partition data different
  right_inverse := fun partition => join_split_anchor_partition partition different

theorem joined_partition_layer_weight {h a : V} (listing : FiniteListing V)
    (data : AnchorPartitionData V h a) :
    partitionLayerWeight listing (joinAnchorPartition data) =
      finiteCardinality ⟨rootedConeDataListing (blockListing listing data.fst) data.snd.fst⟩ *
        partitionLayerWeight (complementListing listing data.fst) data.snd.snd := by
  let rest := partitionRootListing (complementListing listing data.fst) data.snd.snd
  let first : Sum Unit (PartitionRoot data.snd.snd) → Nat := fun value => match value with
    | .inl _ => finiteCardinality ⟨rootedConeDataListing (blockListing listing data.fst) data.snd.fst⟩
    | .inr c => finiteCardinality ⟨rootedConeDataListing
        (partitionFiberListing (complementListing listing data.fst) data.snd.snd c)
        (partitionFiberRoot data.snd.snd c)⟩
  have weights := weighted_product_relabel (sumListing unitListing rest)
    (partitionRootListing listing (joinAnchorPartition data)) (joinedRootLabels data) first
    (fun c => finiteCardinality ⟨rootedConeDataListing
      (partitionFiberListing listing (joinAnchorPartition data) c)
      (partitionFiberRoot (joinAnchorPartition data) c)⟩) (by
        intro value
        cases value with
        | inl value => cases value; exact (joined_anchor_cone_count listing data).symm
        | inr c => exact (joined_complement_cone_count listing data c).symm)
  change _ = partitionLayerWeight listing (joinAnchorPartition data) at weights
  rw [← weights]
  simp only [sumListing, unitListing, List.map_append, List.map_cons, List.map_nil,
    List.map_map, List.prod_append, List.prod_cons, List.prod_nil, Nat.mul_one]
  rfl

theorem joined_selected_partition_weight {h a : V} (listing : FiniteListing V)
    (data : AnchorPartitionData V h a) (k : Nat) :
    (if partitionBlockCount listing (joinAnchorPartition data) = k + 1
      then partitionLayerWeight listing (joinAnchorPartition data) else 0) =
    finiteCardinality ⟨rootedConeDataListing (blockListing listing data.fst) data.snd.fst⟩ *
      (if partitionBlockCount (complementListing listing data.fst) data.snd.snd = k
        then partitionLayerWeight (complementListing listing data.fst) data.snd.snd else 0) := by
  classical
  have blocks := joined_partition_root_count listing data
  change partitionBlockCount listing (joinAnchorPartition data) =
    1 + partitionBlockCount (complementListing listing data.fst) data.snd.snd at blocks
  by_cases selected : partitionBlockCount (complementListing listing data.fst) data.snd.snd = k
  · rw [if_pos (by omega), if_pos selected]
    exact joined_partition_layer_weight listing data
  · rw [if_neg (by omega), if_neg selected, Nat.mul_zero]

theorem anchor_block_weighted_count {h a : V} (listing : FiniteListing V)
    (block : AnchoredBlock V h a) (k : Nat) :
    ((productListing (blockListing listing block)
      (pointedPartitionListing (complementListing listing block) (complementRoot block))).elements.map
        (fun choices => finiteCardinality ⟨rootedConeDataListing (blockListing listing block) choices.fst⟩ *
          (if partitionBlockCount (complementListing listing block) choices.snd = k
            then partitionLayerWeight (complementListing listing block) choices.snd else 0))).sum =
      (blockListing listing block).elements.length * ConeNumber (blockListing listing block).elements.length *
        finiteCardinality ⟨coneLayerBlockListing (complementListing listing block) (complementRoot block) k⟩ := by
  classical
  rw [weighted_product_sum]
  have inner : ∀ root : BlockLabel block,
      ((pointedPartitionListing (complementListing listing block) (complementRoot block)).elements.map
        (fun partition => finiteCardinality ⟨rootedConeDataListing (blockListing listing block) root⟩ *
          (if partitionBlockCount (complementListing listing block) partition = k
            then partitionLayerWeight (complementListing listing block) partition else 0))).sum =
      ConeNumber (blockListing listing block).elements.length *
        finiteCardinality ⟨coneLayerBlockListing (complementListing listing block) (complementRoot block) k⟩ := by
    intro root
    rw [sum_map_mul_left, rooted_cone_count_by_size,
      ← cone_layer_block_weighted_count (complementListing listing block) (complementRoot block) k]
  rw [congrArg List.sum (List.map_congr_left (fun root _ => inner root)), sum_map_constant, Nat.mul_assoc]

/-- Separate the anchor's actual pointed cone block, summing over all
possible anchor-containing subsets. The m*g(m) content factor is derived
from root independence; the remaining partition has exactly k blocks.
Grouping this subset sum by m yields the manuscript's binomial recurrence. -/
theorem cone_layer_anchored_recurrence (listing : FiniteListing V) (h a : V)
    (different : a ≠ h) (k : Nat) :
    finiteCardinality ⟨coneLayerBlockListing listing h (k + 1)⟩ =
      ((anchoredBlockListing listing h a).elements.map (fun block =>
        (blockListing listing block).elements.length * ConeNumber (blockListing listing block).elements.length *
          finiteCardinality ⟨coneLayerBlockListing
            (complementListing listing block) (complementRoot block) k⟩)).sum := by
  classical
  rw [cone_layer_block_weighted_count]
  have reindex := weighted_sum_relabel (anchorPartitionListing listing h a)
    (pointedPartitionListing listing h) (anchorPartitionLabels different)
    (fun data => if partitionBlockCount listing (joinAnchorPartition data) = k + 1
      then partitionLayerWeight listing (joinAnchorPartition data) else 0)
    (fun partition => if partitionBlockCount listing partition = k + 1
      then partitionLayerWeight listing partition else 0) (fun _ => rfl)
  rw [← reindex]
  have separate : ((anchorPartitionListing listing h a).elements.map
      (fun data => if partitionBlockCount listing (joinAnchorPartition data) = k + 1
        then partitionLayerWeight listing (joinAnchorPartition data) else 0)).sum =
      ((anchorPartitionListing listing h a).elements.map (fun data =>
        finiteCardinality ⟨rootedConeDataListing (blockListing listing data.fst) data.snd.fst⟩ *
          (if partitionBlockCount (complementListing listing data.fst) data.snd.snd = k
            then partitionLayerWeight (complementListing listing data.fst) data.snd.snd else 0))).sum :=
    congrArg List.sum (List.map_congr_left (fun data _ => joined_selected_partition_weight listing data k))
  rw [separate]
  exact (weighted_sigma_sum (anchoredBlockListing listing h a) (fun block =>
      productListing (blockListing listing block)
        (pointedPartitionListing (complementListing listing block) (complementRoot block)))
      (fun data : AnchorPartitionData V h a =>
        finiteCardinality ⟨rootedConeDataListing (blockListing listing data.fst) data.snd.fst⟩ *
          (if partitionBlockCount (complementListing listing data.fst) data.snd.snd = k
            then partitionLayerWeight (complementListing listing data.fst) data.snd.snd else 0))).trans
    (congrArg List.sum (List.map_congr_left (fun block _ => anchor_block_weighted_count listing block k)))

end ReducibleFlow.Formal

