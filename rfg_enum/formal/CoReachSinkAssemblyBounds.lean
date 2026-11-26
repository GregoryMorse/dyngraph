module
public import CoReachSinkAssemblies
public import AcyclicAssemblyTable

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {C : Type v} {P : Type p}

theorem co_reach_sink_pool_empty_heads_count (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) (empty : heads.elements.length = 0) :
    finiteCardinality ⟨coReachSinkPoolHeaderGraphListing pools tails heads owner⟩ =
      finiteCardinality ⟨reachableSinkPoolHeaderGraphListing pools tails heads owner⟩ := by
  have noHead : ∀ head : C, False := by
    intro head
    have member := heads.complete head
    rw [List.length_eq_zero_iff.mp empty] at member
    cases member
  exact cardinality_bijection _ _ Subtype.val (fun graph => ⟨graph, fun head => False.elim (noHead head)⟩)
    (fun _ => Subtype.ext rfl) (fun _ => rfl)

theorem partition_co_reach_sink_empty_heads_count {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) (empty : partitionBlockCount vertices partition = 0) :
    finiteCardinality ⟨partitionCoReachSinkAssemblyListing pools vertices partition⟩ =
      finiteCardinality ⟨partitionReachableSinkAssemblyListing pools vertices partition⟩ := by
  rw [cardinality_product ⟨partitionRegionListing vertices partition⟩
      ⟨coReachSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
        (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)⟩,
    cardinality_product ⟨partitionRegionListing vertices partition⟩
      ⟨reachableSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
        (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)⟩]
  exact congrArg (fun count => finiteCardinality ⟨partitionRegionListing vertices partition⟩ * count)
    (co_reach_sink_pool_empty_heads_count pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) empty)

theorem region_co_reach_sink_zero_blocks_count (pools : FiniteListing P)
    (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨regionCoReachSinkAssemblyListing pools vertices h 0⟩ =
      finiteCardinality ⟨regionReachableSinkAssemblyListing pools vertices h 0⟩ := by
  have sinkCount := cardinality_sigma (selectedPartitionListing vertices h 0)
    (fun partition => ⟨partitionCoReachSinkAssemblyListing pools vertices partition.val⟩)
    ⟨regionCoReachSinkAssemblyListing pools vertices h 0⟩
  have allCount := cardinality_sigma (selectedPartitionListing vertices h 0)
    (fun partition => ⟨partitionReachableSinkAssemblyListing pools vertices partition.val⟩)
    ⟨regionReachableSinkAssemblyListing pools vertices h 0⟩
  exact sinkCount.trans ((congrArg List.sum (List.map_congr_left
    (l := (selectedPartitionListing vertices h 0).elements)
    (fun partition _ => partition_co_reach_sink_empty_heads_count pools vertices partition.val partition.property))).trans allCount.symm)

theorem region_co_reach_sink_zero_column (a n : Nat) :
    RegionCoReachSinkAssemblyNumber a n 0 = if n = 0 then 1 else 0 := by
  unfold RegionCoReachSinkAssemblyNumber
  rw [region_co_reach_sink_zero_blocks_count (finListing a) (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩,
    region_reachable_sink_number_minuend, region_reachable_pool_number_zero_column]
  cases n with
  | zero => rw [region_acyclic_assembly_number_empty]; rfl
  | succ n => rw [region_acyclic_assembly_number_nonempty_zero, Nat.zero_mul, if_neg (by omega)]

theorem region_co_reach_sink_number_empty (a : Nat) : RegionCoReachSinkAssemblyNumber a 0 0 = 1 :=
  region_co_reach_sink_zero_column a 0

theorem region_co_reach_sink_number_above_size (a n k : Nat) (above : n < k) :
    RegionCoReachSinkAssemblyNumber a n k = 0 := by
  apply cardinality_empty
  intro assembly
  have bound := pointed_partition_block_bound (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ assembly.fst.val
  rw [fin_listing_length, assembly.fst.property] at bound
  omega

end ReducibleFlow.Formal

