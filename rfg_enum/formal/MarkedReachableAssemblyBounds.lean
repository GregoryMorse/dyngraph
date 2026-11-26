module
public import TwoColorSubsetGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p c
variable {V : Type u} {P : Type p} {C : Type c}

open Classical

theorem region_block_number_zero_column (n : Nat) :
    (RegionBlockNumber n 0 : Int) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => rw [region_block_number_empty]; rfl
  | succ n => rw [region_block_number_nonempty_zero]; rfl

theorem marked_sink_assembly_table_zero_column (unmarked marked : Nat) :
    markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber unmarked marked 0 =
      if unmarked = 0 ∧ marked = 0 then 1 else 0 := by
  unfold markedSinkAssemblyTable
  rw [int_prefix_sum_succ, int_prefix_sum_zero, Int.zero_add]
  simp only [Nat.sub_zero, alternating_sign_zero, Int.one_mul, Nat.mul_zero, Nat.pow_zero,
    Int.natCast_one, Int.mul_one, region_acyclic_assembly_zero_column, region_block_number_zero_column]
  by_cases first : unmarked = 0 <;> by_cases second : marked = 0 <;> simp [first, second]

theorem marked_sink_assembly_table_above_size (unmarked marked k : Nat) (above : unmarked + marked < k) :
    markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber unmarked marked k = 0 := by
  unfold markedSinkAssemblyTable
  apply int_prefix_sum_all_zero
  intro m bounded
  by_cases right : marked < m
  · rw [region_block_number_above_size marked m right, Int.natCast_zero, Int.mul_zero, Int.zero_mul]
  · rw [region_acyclic_assembly_number_above_size unmarked (k - m) (by omega),
      Int.natCast_zero, Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem fixed_reachable_marked_sink_count_above_size (pools : FiniteListing P) (vertices : FiniteListing V)
    (h : V) (marked : V → Prop) (k : Nat) (above : vertices.elements.length - 1 < k) :
    fixedReachableMarkedSinkPoolAssemblyCount pools vertices h marked k = 0 := by
  rw [fixed_reachable_marked_sink_pool_partition_sum]
  have terms : ∀ partition : SaturatedPointedPartition V h marked,
      fixedReachableMarkedSinkPoolPartitionWeight pools vertices marked k partition = 0 := by
    intro partition
    unfold fixedReachableMarkedSinkPoolPartitionWeight
    have bound := pointed_partition_block_bound vertices h partition.val
    exact if_neg (by omega)
  rw [congrArg List.sum (List.map_congr_left (fun partition _ => terms partition))]
  exact sum_map_zero_integer _

theorem marked_reachable_assembly_number_above_size (a unmarked marked k : Nat) (above : unmarked + marked < k) :
    MarkedReachableAssemblyNumber a unmarked marked k = 0 := by
  apply fixed_reachable_marked_sink_count_above_size
  simp only [sumListing, List.length_append, List.length_map, fin_listing_length]
  omega

theorem reachable_marked_sink_pool_empty_heads_count (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) (marked : C → Prop) (empty : heads.elements.length = 0) :
    finiteCardinality ⟨reachableMarkedSinkPoolHeaderGraphListing pools tails heads owner marked⟩ =
      finiteCardinality ⟨markedSinkPoolHeaderGraphListing pools tails heads owner marked⟩ := by
  have noHead : ∀ head : C, False := by
    intro head
    have member := heads.complete head
    rw [List.length_eq_zero_iff.mp empty] at member
    cases member
  exact cardinality_bijection _ _ Subtype.val (fun graph => ⟨graph, fun head => False.elim (noHead head)⟩)
    (fun _ => Subtype.ext rfl) (fun _ => rfl)

theorem partition_reachable_marked_sink_zero_blocks {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) (marked : PartitionRoot partition → Prop)
    (empty : partitionBlockCount vertices partition = 0) :
    finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing pools vertices partition marked⟩ =
      finiteCardinality ⟨partitionMarkedSinkPoolAssemblyListing pools vertices partition marked⟩ := by
  rw [cardinality_product ⟨partitionRegionListing vertices partition⟩
    ⟨reachableMarkedSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked⟩,
    cardinality_product ⟨partitionRegionListing vertices partition⟩
      ⟨markedSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
        (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked⟩]
  exact congrArg (fun count => finiteCardinality ⟨partitionRegionListing vertices partition⟩ * count)
    (reachable_marked_sink_pool_empty_heads_count pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked empty)

theorem fixed_reachable_marked_sink_zero_blocks (pools : FiniteListing P) (vertices : FiniteListing V)
    (h : V) (marked : V → Prop) :
    fixedReachableMarkedSinkPoolAssemblyCount pools vertices h marked 0 =
      fixedMarkedSinkPoolAssemblyCount pools vertices h marked 0 := by
  rw [fixed_reachable_marked_sink_pool_partition_sum, fixed_marked_sink_pool_partition_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  unfold fixedReachableMarkedSinkPoolPartitionWeight fixedMarkedSinkPoolPartitionWeight
  by_cases empty : partitionBlockCount vertices partition.val = 0
  · rw [if_pos empty, if_pos empty, partition_reachable_marked_sink_zero_blocks pools vertices partition.val
      (fun root => marked root.val) empty]
  · rw [if_neg empty, if_neg empty]

theorem marked_reachable_assembly_number_zero_column (a unmarked marked : Nat) :
    MarkedReachableAssemblyNumber a unmarked marked 0 = if unmarked = 0 ∧ marked = 0 then 1 else 0 := by
  have actual := fixed_reachable_marked_sink_pool_count_by_color_sizes
    (h := Sum.inl ()) (marked := twoColorVertexMarks)
    (show ¬ twoColorVertexMarks (Sum.inl () : Sum Unit (Sum (Fin unmarked) (Fin marked))) from fun impossible => impossible)
    a (sumListing unitListing (sumListing (finListing unmarked) (finListing marked))) 0
  rw [two_color_unmarked_count, two_color_marked_count, fin_listing_length, fin_listing_length] at actual
  rw [← actual, fixed_reachable_marked_sink_zero_blocks, fixed_marked_sink_pool_assembly_count,
    Nat.mul_zero, Nat.pow_zero, Int.natCast_one, Int.one_mul,
    fixed_marked_sink_assembly_table_exact
      (show ¬ twoColorVertexMarks (Sum.inl () : Sum Unit (Sum (Fin unmarked) (Fin marked))) from fun impossible => impossible),
    two_color_unmarked_count, two_color_marked_count, fin_listing_length, fin_listing_length,
    marked_sink_assembly_table_zero_column]

end ReducibleFlow.Formal

