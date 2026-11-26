module
public import FinitePrefixSum

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

/-- Independent decoration weight at a fixed root of each block.
The region-family specialization below connects these weights to
actual strongly connected T1/T2-reducible graph structures. -/
noncomputable def blockWeight (rootedCount : Nat → Nat) {h : V} (listing : FiniteListing V)
    (partition : PointedPartition V h) : Nat :=
  ((partitionRootListing listing partition).elements.map (fun c =>
    rootedCount (partitionFiberListing listing partition c).elements.length)).prod

noncomputable def blockWeightNumber (rootedCount : Nat → Nat) (listing : FiniteListing V) (h : V) (k : Nat) : Nat := by
  classical
  exact ((pointedPartitionListing listing h).elements.map (fun partition =>
    if partitionBlockCount listing partition = k then blockWeight rootedCount listing partition else 0)).sum

theorem block_weight_relabel (rootedCount : Nat → Nat) {h : V} {j : W}
    (source : FiniteListing V) (target : FiniteListing W) (iso : LabelIso V W)
    (roots : iso.forward h = j) (partition : PointedPartition V h) :
    blockWeight rootedCount source partition =
      blockWeight rootedCount target (transportPointedPartition iso roots partition) :=
  weighted_product_relabel (partitionRootListing source partition)
    (partitionRootListing target (transportPointedPartition iso roots partition))
    (partitionRootLabels iso roots partition) _ _ (fun c => congrArg rootedCount
      (bijection_listing_length (partitionFiberListing source partition c)
        (partitionFiberListing target (transportPointedPartition iso roots partition)
          (transportedPartitionRoot iso roots partition c))
        (partitionFiberLabels iso roots partition c).forward (partitionFiberLabels iso roots partition c).backward
        (partitionFiberLabels iso roots partition c).left_inverse (partitionFiberLabels iso roots partition c).right_inverse))

theorem block_weight_number_relabel (rootedCount : Nat → Nat) {h : V} {j : W}
    (source : FiniteListing V) (target : FiniteListing W) (iso : LabelIso V W)
    (roots : iso.forward h = j) (k : Nat) :
    blockWeightNumber rootedCount source h k = blockWeightNumber rootedCount target j k := by
  classical
  apply weighted_sum_relabel (pointedPartitionListing source h) (pointedPartitionListing target j)
    (pointedPartitionLabels iso roots)
  intro partition
  rw [partition_block_count_relabel source target iso roots partition,
    block_weight_relabel rootedCount source target iso roots partition]
  rfl

noncomputable def WeightedBlockNumber (rootedCount : Nat → Nat) (n k : Nat) : Nat :=
  blockWeightNumber rootedCount (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ k

theorem block_weight_number_by_size (rootedCount : Nat → Nat) (listing : FiniteListing V) (h : V) (k : Nat) :
    blockWeightNumber rootedCount listing h k = WeightedBlockNumber rootedCount (listing.elements.length - 1) k := by
  have positive := finite_listing_positive listing h
  let target := finListing (listing.elements.length - 1 + 1)
  have same : listing.elements.length = target.elements.length := by rw [fin_listing_length]; omega
  exact block_weight_number_relabel rootedCount listing target
    (equalSizeRootedLabelIso listing target same h ⟨0, Nat.zero_lt_succ _⟩)
    (equal_size_rooted_labels listing target same) k

theorem joined_block_weight (rootedCount : Nat → Nat) {h a : V} (listing : FiniteListing V)
    (data : AnchorPartitionData V h a) :
    blockWeight rootedCount listing (joinAnchorPartition data) =
      rootedCount (blockListing listing data.fst).elements.length *
        blockWeight rootedCount (complementListing listing data.fst) data.snd.snd := by
  let rest := partitionRootListing (complementListing listing data.fst) data.snd.snd
  let first : Sum Unit (PartitionRoot data.snd.snd) → Nat := fun value => match value with
    | .inl _ => rootedCount (blockListing listing data.fst).elements.length
    | .inr c => rootedCount (partitionFiberListing (complementListing listing data.fst) data.snd.snd c).elements.length
  have weights := weighted_product_relabel (sumListing unitListing rest)
    (partitionRootListing listing (joinAnchorPartition data)) (joinedRootLabels data) first
    (fun c => rootedCount (partitionFiberListing listing (joinAnchorPartition data) c).elements.length) (by
      intro value
      cases value with
      | inl value =>
        cases value
        exact congrArg rootedCount (bijection_listing_length
          (partitionFiberListing listing (joinAnchorPartition data) (joinedAnchorRoot data))
          (blockListing listing data.fst) (joinedAnchorFiberLabels data).forward
          (joinedAnchorFiberLabels data).backward (joinedAnchorFiberLabels data).left_inverse
          (joinedAnchorFiberLabels data).right_inverse).symm
      | inr c =>
        exact congrArg rootedCount (bijection_listing_length
          (partitionFiberListing listing (joinAnchorPartition data) (joinedComplementRoot data c))
          (partitionFiberListing (complementListing listing data.fst) data.snd.snd c)
          (joinedComplementFiberLabels data c).forward (joinedComplementFiberLabels data c).backward
          (joinedComplementFiberLabels data c).left_inverse (joinedComplementFiberLabels data c).right_inverse).symm)
  change _ = blockWeight rootedCount listing (joinAnchorPartition data) at weights
  rw [← weights]
  simp only [sumListing, unitListing, List.map_append, List.map_cons, List.map_nil,
    List.map_map, List.prod_append, List.prod_cons, List.prod_nil, Nat.mul_one]
  rfl

theorem joined_selected_block_weight (rootedCount : Nat → Nat) {h a : V} (listing : FiniteListing V)
    (data : AnchorPartitionData V h a) (k : Nat) :
    (if partitionBlockCount listing (joinAnchorPartition data) = k + 1
      then blockWeight rootedCount listing (joinAnchorPartition data) else 0) =
    rootedCount (blockListing listing data.fst).elements.length *
      (if partitionBlockCount (complementListing listing data.fst) data.snd.snd = k
        then blockWeight rootedCount (complementListing listing data.fst) data.snd.snd else 0) := by
  classical
  have blocks := joined_partition_root_count listing data
  change partitionBlockCount listing (joinAnchorPartition data) =
    1 + partitionBlockCount (complementListing listing data.fst) data.snd.snd at blocks
  by_cases selected : partitionBlockCount (complementListing listing data.fst) data.snd.snd = k
  · rw [if_pos (by omega), if_pos selected]
    exact joined_block_weight rootedCount listing data
  · rw [if_neg (by omega), if_neg selected, Nat.mul_zero]

theorem anchor_generic_block_weighted_count (rootedCount : Nat → Nat) {h a : V}
    (listing : FiniteListing V) (block : AnchoredBlock V h a) (k : Nat) :
    ((productListing (blockListing listing block)
      (pointedPartitionListing (complementListing listing block) (complementRoot block))).elements.map
        (fun choices => rootedCount (blockListing listing block).elements.length *
          (if partitionBlockCount (complementListing listing block) choices.snd = k
            then blockWeight rootedCount (complementListing listing block) choices.snd else 0))).sum =
      (blockListing listing block).elements.length * rootedCount (blockListing listing block).elements.length *
        blockWeightNumber rootedCount (complementListing listing block) (complementRoot block) k := by
  classical
  rw [weighted_product_sum]
  have inner : ∀ root : BlockLabel block,
      ((pointedPartitionListing (complementListing listing block) (complementRoot block)).elements.map
        (fun partition => rootedCount (blockListing listing block).elements.length *
          (if partitionBlockCount (complementListing listing block) partition = k
            then blockWeight rootedCount (complementListing listing block) partition else 0))).sum =
      rootedCount (blockListing listing block).elements.length *
        blockWeightNumber rootedCount (complementListing listing block) (complementRoot block) k := by
    intro _
    exact sum_map_mul_left _ _ _
  rw [congrArg List.sum (List.map_congr_left (fun root _ => inner root)), sum_map_constant, Nat.mul_assoc]

theorem block_weight_anchored_recurrence (rootedCount : Nat → Nat) (listing : FiniteListing V)
    (h a : V) (different : a ≠ h) (k : Nat) :
    blockWeightNumber rootedCount listing h (k + 1) =
      ((anchoredBlockListing listing h a).elements.map (fun block =>
        (blockListing listing block).elements.length * rootedCount (blockListing listing block).elements.length *
          blockWeightNumber rootedCount (complementListing listing block) (complementRoot block) k)).sum := by
  classical
  have reindex := weighted_sum_relabel (anchorPartitionListing listing h a)
    (pointedPartitionListing listing h) (anchorPartitionLabels different)
    (fun data => if partitionBlockCount listing (joinAnchorPartition data) = k + 1
      then blockWeight rootedCount listing (joinAnchorPartition data) else 0)
    (fun partition => if partitionBlockCount listing partition = k + 1
      then blockWeight rootedCount listing partition else 0) (fun _ => rfl)
  change _ = _ at reindex
  change ((pointedPartitionListing listing h).elements.map _).sum = _
  rw [← reindex]
  have separate : ((anchorPartitionListing listing h a).elements.map
      (fun data => if partitionBlockCount listing (joinAnchorPartition data) = k + 1
        then blockWeight rootedCount listing (joinAnchorPartition data) else 0)).sum =
      ((anchorPartitionListing listing h a).elements.map (fun data =>
        rootedCount (blockListing listing data.fst).elements.length *
          (if partitionBlockCount (complementListing listing data.fst) data.snd.snd = k
            then blockWeight rootedCount (complementListing listing data.fst) data.snd.snd else 0))).sum :=
    congrArg List.sum (List.map_congr_left (fun data _ => joined_selected_block_weight rootedCount listing data k))
  rw [separate]
  exact (weighted_sigma_sum (anchoredBlockListing listing h a) (fun block =>
      productListing (blockListing listing block)
        (pointedPartitionListing (complementListing listing block) (complementRoot block)))
      (fun data : AnchorPartitionData V h a => rootedCount (blockListing listing data.fst).elements.length *
        (if partitionBlockCount (complementListing listing data.fst) data.snd.snd = k
          then blockWeight rootedCount (complementListing listing data.fst) data.snd.snd else 0))).trans
    (congrArg List.sum (List.map_congr_left (fun block _ => anchor_generic_block_weighted_count rootedCount listing block k)))

theorem block_weight_number_above_size (rootedCount : Nat → Nat) (listing : FiniteListing V)
    (h : V) (k : Nat) (above : listing.elements.length - 1 < k) :
    blockWeightNumber rootedCount listing h k = 0 := by
  classical
  have zero : ∀ partition : PointedPartition V h,
      (if partitionBlockCount listing partition = k then blockWeight rootedCount listing partition else 0) = 0 := by
    intro partition
    have bound := cone_layer_roots_bounded listing
      ⟨partition, fun c => starRootedCone (partitionFiberRoot partition c)⟩
    change partitionBlockCount listing partition ≤ listing.elements.length - 1 at bound
    rw [if_neg (by omega)]
  change ((pointedPartitionListing listing h).elements.map _).sum = _
  rw [congrArg List.sum (List.map_congr_left (fun partition _ => zero partition))]
  exact sum_map_zero_weights _

end ReducibleFlow.Formal

