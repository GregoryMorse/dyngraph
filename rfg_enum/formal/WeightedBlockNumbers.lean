module
public import BlockWeights

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem singleton_partition_block_count {h : V} (listing : FiniteListing V)
    (singleton : ∀ v, v = h) (partition : PointedPartition V h) : partitionBlockCount listing partition = 0 :=
  (cone_layer_zero_iff_singleton listing
    ⟨partition, fun c => starRootedCone (partitionFiberRoot partition c)⟩).mpr singleton

theorem singleton_partition_block_weight (rootedCount : Nat → Nat) {h : V}
    (listing : FiniteListing V) (singleton : ∀ v, v = h) (partition : PointedPartition V h) :
    blockWeight rootedCount listing partition = 1 := by
  have zero := singleton_partition_block_count listing singleton partition
  have empty : (partitionRootListing listing partition).elements = [] := List.length_eq_zero_iff.mp zero
  unfold blockWeight
  rw [empty]
  rfl

theorem block_weight_number_singleton (rootedCount : Nat → Nat) (listing : FiniteListing V)
    (h : V) (singleton : ∀ v, v = h) (k : Nat) :
    blockWeightNumber rootedCount listing h k = if k = 0 then 1 else 0 := by
  classical
  let labels : LabelIso (PointedPartition V h) Unit := {
    forward := fun _ => ()
    backward := fun _ => singletonPointedPartition h singleton
    left_inverse := fun partition => pointed_partition_ext (funext (fun v => (singleton (partition.owner v)).symm))
    right_inverse := fun value => by cases value; rfl }
  have weights := weighted_sum_relabel (pointedPartitionListing listing h) unitListing labels
    (fun partition => if partitionBlockCount listing partition = k then blockWeight rootedCount listing partition else 0)
    (fun _ => if k = 0 then 1 else 0) (by
      intro partition
      rw [singleton_partition_block_count listing singleton partition,
        singleton_partition_block_weight rootedCount listing singleton partition]
      simp [eq_comm])
  change blockWeightNumber rootedCount listing h k = _ at weights
  exact weights.trans (by simp only [unitListing, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero])

theorem block_weight_number_nonempty_zero (rootedCount : Nat → Nat) (listing : FiniteListing V)
    (h : V) (nontrivial : ∃ v, v ≠ h) : blockWeightNumber rootedCount listing h 0 = 0 := by
  classical
  have zero : ∀ partition : PointedPartition V h,
      (if partitionBlockCount listing partition = 0 then blockWeight rootedCount listing partition else 0) = 0 := by
    intro partition
    have nonzero : partitionBlockCount listing partition ≠ 0 := by
      intro zero
      have singleton := (cone_layer_zero_iff_singleton listing
        ⟨partition, fun c => starRootedCone (partitionFiberRoot partition c)⟩).mp zero
      obtain ⟨v, different⟩ := nontrivial
      exact different (singleton v)
    rw [if_neg nonzero]
  change ((pointedPartitionListing listing h).elements.map _).sum = _
  rw [congrArg List.sum (List.map_congr_left (fun partition _ => zero partition))]
  exact sum_map_zero_weights _

theorem weighted_block_number_empty (rootedCount : Nat → Nat) : WeightedBlockNumber rootedCount 0 0 = 1 := by
  exact block_weight_number_singleton rootedCount (finListing 1) ⟨0, by omega⟩
    (fun v => Fin.ext (by omega)) 0

theorem weighted_block_number_empty_positive (rootedCount : Nat → Nat) (k : Nat) :
    WeightedBlockNumber rootedCount 0 (k + 1) = 0 := by
  have singleton := block_weight_number_singleton rootedCount (finListing 1) ⟨0, by omega⟩
    (fun v => Fin.ext (by omega)) (k + 1)
  simpa [WeightedBlockNumber] using singleton

theorem weighted_block_number_nonempty_zero (rootedCount : Nat → Nat) (n : Nat) :
    WeightedBlockNumber rootedCount (n + 1) 0 = 0 :=
  block_weight_number_nonempty_zero rootedCount (finListing (n + 2)) ⟨0, by omega⟩
    ⟨⟨1, by omega⟩, fun wrong => by have impossible : (1 : Nat) = 0 := congrArg Fin.val wrong; omega⟩

theorem weighted_block_number_above_size (rootedCount : Nat → Nat) (n k : Nat) (above : n < k) :
    WeightedBlockNumber rootedCount n k = 0 :=
  block_weight_number_above_size rootedCount (finListing (n + 1)) ⟨0, by omega⟩ k
    (by rw [fin_listing_length]; omega)

theorem complement_block_weight_number_by_size (rootedCount : Nat → Nat) {h a : V}
    (listing : FiniteListing V) (block : AnchoredBlock V h a) (k : Nat) :
    blockWeightNumber rootedCount (complementListing listing block) (complementRoot block) k =
      WeightedBlockNumber rootedCount (listing.elements.length - 1 - (blockListing listing block).elements.length) k := by
  rw [block_weight_number_by_size]
  have size := anchored_block_complement_size listing block
  exact congrArg (fun size => WeightedBlockNumber rootedCount size k) (by rw [size]; omega)

theorem block_weight_anchored_numerical (rootedCount : Nat → Nat) (listing : FiniteListing V)
    (h a : V) (different : a ≠ h) (k : Nat) :
    blockWeightNumber rootedCount listing h (k + 1) =
      ((finListing (listing.elements.length - 1)).elements.map (fun i =>
        Binomial (listing.elements.length - 2) i.val * (i.val + 1) * rootedCount (i.val + 1) *
          WeightedBlockNumber rootedCount (listing.elements.length - 1 - (i.val + 1)) k)).sum := by
  classical
  rw [block_weight_anchored_recurrence rootedCount listing h a different k]
  let weight : Fin (listing.elements.length - 1) → Nat := fun i =>
    (i.val + 1) * rootedCount (i.val + 1) *
      WeightedBlockNumber rootedCount (listing.elements.length - 1 - (i.val + 1)) k
  have pointwise : ∀ block : AnchoredBlock V h a,
      (blockListing listing block).elements.length * rootedCount (blockListing listing block).elements.length *
        blockWeightNumber rootedCount (complementListing listing block) (complementRoot block) k =
      weight (anchoredBlockTag listing block) := by
    intro block
    rw [complement_block_weight_number_by_size]
    unfold weight
    rw [anchored_block_tag_size]
  rw [congrArg List.sum (List.map_congr_left (fun block _ => pointwise block))]
  have grouped := finite_weighted_grouping (anchoredBlockListing listing h a).elements
    (finListing (listing.elements.length - 1)) (anchoredBlockTag listing) weight
  rw [grouped]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [anchored_block_tag_filter_count listing h a different i]
  simp only [weight, Nat.mul_assoc]

theorem weighted_block_number_recurrence (rootedCount : Nat → Nat) (n k : Nat) :
    WeightedBlockNumber rootedCount (n + 1) (k + 1) =
      ((finListing (n + 1)).elements.map (fun i => Binomial n i.val * (i.val + 1) *
        rootedCount (i.val + 1) * WeightedBlockNumber rootedCount (n - i.val) k)).sum := by
  have recurrence := block_weight_anchored_numerical rootedCount (finListing (n + 2)) ⟨0, by omega⟩ ⟨1, by omega⟩
    (fun wrong => by have values : (1 : Nat) = 0 := congrArg Fin.val wrong; omega) k
  have bound : (finListing (n + 2)).elements.length - 1 = n + 1 := by rw [fin_listing_length]; omega
  rw [bound] at recurrence
  have weights : ∀ i : Fin (n + 1),
      Binomial ((finListing (n + 2)).elements.length - 2) i.val * (i.val + 1) * rootedCount (i.val + 1) *
        WeightedBlockNumber rootedCount (n + 1 - (i.val + 1)) k =
      Binomial n i.val * (i.val + 1) * rootedCount (i.val + 1) * WeightedBlockNumber rootedCount (n - i.val) k := by
    intro i
    rw [fin_listing_length, Nat.add_sub_cancel]
    have subtract : n + 1 - (i.val + 1) = n - i.val := by omega
    rw [subtract]
  exact recurrence.trans (congrArg List.sum (List.map_congr_left (fun i _ => weights i)))

theorem weighted_block_number_recurrence_truncated (rootedCount : Nat → Nat) (n k : Nat) (bounded : k ≤ n) :
    WeightedBlockNumber rootedCount (n + 1) (k + 1) =
      ((finListing (n - k + 1)).elements.map (fun i => Binomial n i.val * (i.val + 1) *
        rootedCount (i.val + 1) * WeightedBlockNumber rootedCount (n - i.val) k)).sum := by
  rw [weighted_block_number_recurrence]
  let weight : Nat → Nat := fun i =>
    Binomial n i * (i + 1) * rootedCount (i + 1) * WeightedBlockNumber rootedCount (n - i) k
  change NatPrefixSum (n + 1) weight = NatPrefixSum (n - k + 1) weight
  apply nat_prefix_sum_truncate weight (n - k + 1) (n + 1)
  · omega
  · intro i lower upper
    have above : n - i < k := by omega
    unfold weight
    rw [weighted_block_number_above_size rootedCount (n - i) k above, Nat.mul_zero]

theorem block_table_agrees_weighted_partitions (rootedCount : Nat → Nat) (n k : Nat) :
    BlockTable (fun m => m * rootedCount m) n k = WeightedBlockNumber rootedCount n k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      cases k with
      | zero => rw [BlockTable, weighted_block_number_empty]
      | succ k => rw [BlockTable, weighted_block_number_empty_positive]
    | succ n =>
      cases k with
      | zero => rw [BlockTable, weighted_block_number_nonempty_zero]
      | succ k =>
        rw [block_table_recurrence, weighted_block_number_recurrence]
        apply congrArg List.sum
        apply List.map_congr_left
        intro i _
        rw [ih (n - i.val) (by omega) k]
        simp only [Nat.mul_assoc]

end ReducibleFlow.Formal

