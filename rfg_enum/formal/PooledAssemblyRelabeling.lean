module
public import PooledRegionAssemblies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w p
variable {V : Type u} {W : Type w} {P : Type p}

theorem partition_reachable_pool_count_relabel {h : V} {j : W} (pools : FiniteListing P)
    (source : FiniteListing V) (target : FiniteListing W) (iso : LabelIso V W)
    (roots : iso.forward h = j) (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionReachablePoolAssemblyListing pools source partition⟩ =
      finiteCardinality ⟨partitionReachablePoolAssemblyListing pools target (transportPointedPartition iso roots partition)⟩ := by
  rw [partition_reachable_pool_assembly_count pools source partition,
    partition_reachable_pool_assembly_count pools target (transportPointedPartition iso roots partition),
    block_weight_relabel StrongRootNumber source target iso roots partition]
  apply congrArg (fun count => blockWeight StrongRootNumber target (transportPointedPartition iso roots partition) * count)
  exact reachable_pool_header_graph_count_relabel pools
    (subtypeListing source (fun v => v ≠ h)) (subtypeListing target (fun v => v ≠ j))
    (partitionRootListing source partition) (partitionRootListing target (transportPointedPartition iso roots partition))
    (partitionNonrootLabels iso roots) (partitionRootLabels iso roots partition) _ _
    (partition_header_owner_relabel iso roots partition)

theorem region_reachable_pool_partition_sum (pools : FiniteListing P) (vertices : FiniteListing V) (h : V) (k : Nat) :
    finiteCardinality ⟨regionReachablePoolAssemblyListing pools vertices h k⟩ =
      ((pointedPartitionListing vertices h).elements.map (fun partition =>
        if partitionBlockCount vertices partition = k then
          finiteCardinality ⟨partitionReachablePoolAssemblyListing pools vertices partition⟩ else 0)).sum := by
  classical
  have counted := cardinality_sigma (selectedPartitionListing vertices h k)
    (fun partition => ⟨partitionReachablePoolAssemblyListing pools vertices partition.val⟩)
    ⟨regionReachablePoolAssemblyListing pools vertices h k⟩
  exact counted.trans (weighted_subtype_sum (pointedPartitionListing vertices h)
    (fun partition => partitionBlockCount vertices partition = k)
    (fun partition => finiteCardinality ⟨partitionReachablePoolAssemblyListing pools vertices partition⟩))

theorem region_reachable_pool_count_relabel {h : V} {j : W} (pools : FiniteListing P)
    (source : FiniteListing V) (target : FiniteListing W) (iso : LabelIso V W)
    (roots : iso.forward h = j) (k : Nat) :
    finiteCardinality ⟨regionReachablePoolAssemblyListing pools source h k⟩ =
      finiteCardinality ⟨regionReachablePoolAssemblyListing pools target j k⟩ := by
  classical
  rw [region_reachable_pool_partition_sum pools source h k, region_reachable_pool_partition_sum pools target j k]
  apply weighted_sum_relabel (pointedPartitionListing source h) (pointedPartitionListing target j)
    (pointedPartitionLabels iso roots)
  intro partition
  rw [partition_block_count_relabel source target iso roots partition,
    partition_reachable_pool_count_relabel pools source target iso roots partition]
  rfl

theorem region_reachable_pool_count_by_size (a : Nat) (vertices : FiniteListing V) (h : V) (k : Nat) :
    finiteCardinality ⟨regionReachablePoolAssemblyListing (finListing a) vertices h k⟩ =
      RegionReachablePoolAssemblyNumber a (vertices.elements.length - 1) k := by
  have positive := finite_listing_positive vertices h
  let target := finListing (vertices.elements.length - 1 + 1)
  have same : vertices.elements.length = target.elements.length := by rw [fin_listing_length]; omega
  exact region_reachable_pool_count_relabel (finListing a) vertices target
    (equalSizeRootedLabelIso vertices target same h ⟨0, Nat.zero_lt_succ _⟩)
    (equal_size_rooted_labels vertices target same) k

theorem reachable_pool_header_empty_heads_count {C : Type w} (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing C) (owner : V → C) (empty : heads.elements.length = 0) :
    finiteCardinality ⟨reachablePoolHeaderGraphListing pools tails heads owner⟩ =
      finiteCardinality ⟨poolHeaderGraphListing pools tails heads owner⟩ := by
  have noHead : ∀ head : C, False := by
    intro head
    have member := heads.complete head
    rw [List.length_eq_zero_iff.mp empty] at member
    cases member
  exact cardinality_bijection _ _ Subtype.val (fun graph => ⟨graph, fun head => False.elim (noHead head)⟩)
    (fun _ => Subtype.ext rfl) (fun _ => rfl)

theorem region_reachable_pool_zero_blocks (pools : FiniteListing P) (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨regionReachablePoolAssemblyListing pools vertices h 0⟩ =
      finiteCardinality ⟨regionAcyclicAssemblyListing vertices h 0⟩ := by
  have left := cardinality_sigma (selectedPartitionListing vertices h 0)
    (fun partition => ⟨partitionReachablePoolAssemblyListing pools vertices partition.val⟩)
    ⟨regionReachablePoolAssemblyListing pools vertices h 0⟩
  have right := cardinality_sigma (selectedPartitionListing vertices h 0)
    (fun partition => ⟨partitionRegionAssemblyListing vertices partition.val⟩)
    ⟨regionAcyclicAssemblyListing vertices h 0⟩
  refine left.trans (Eq.trans ?_ right.symm)
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [partition_reachable_pool_assembly_count pools vertices partition.val,
    reachable_pool_header_empty_heads_count pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition.val) (regionAssemblyHeaderOwner partition.val) partition.property,
    pool_header_graph_count pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition.val) (regionAssemblyHeaderOwner partition.val),
    partition_region_assembly_count vertices partition.val]
  have count : (partitionRootListing vertices partition.val).elements.length = 0 := partition.property
  rw [count, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]

theorem region_reachable_pool_number_zero_column (a n : Nat) :
    RegionReachablePoolAssemblyNumber a n 0 = RegionAcyclicAssemblyNumber n 0 :=
  region_reachable_pool_zero_blocks (finListing a) (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩

theorem region_reachable_pool_empty_of_all_pool_zero (pools : FiniteListing P) (vertices : FiniteListing V) (h : V) (k : Nat)
    (zero : finiteCardinality ⟨regionPoolAssemblyListing pools vertices h k⟩ = 0) :
    finiteCardinality ⟨regionReachablePoolAssemblyListing pools vertices h k⟩ = 0 := by
  have noAssembly : ∀ assembly : RegionPoolAssembly P vertices h k, False := by
    intro assembly
    have member := (regionPoolAssemblyListing pools vertices h k).complete assembly
    have empty : (regionPoolAssemblyListing pools vertices h k).elements = [] :=
      List.length_eq_zero_iff.mp ((cardinality_from_listing _ (regionPoolAssemblyListing pools vertices h k)).symm.trans zero)
    rw [empty] at member
    cases member
  exact cardinality_empty _ (fun assembly => noAssembly ⟨assembly.fst, assembly.snd.fst, assembly.snd.snd.val⟩)

theorem region_reachable_pool_number_above_size (a n k : Nat) (above : n < k) :
    RegionReachablePoolAssemblyNumber a n k = 0 := by
  apply region_reachable_pool_empty_of_all_pool_zero (finListing a) (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ k
  rw [region_pool_assembly_count (finListing a) (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ k]
  change RegionAcyclicAssemblyNumber n k * _ = 0
  rw [region_acyclic_assembly_number_above_size n k above, Nat.zero_mul]

end ReducibleFlow.Formal

