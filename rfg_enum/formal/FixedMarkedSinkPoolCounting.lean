module
public import MarkedSinkPoolRegionAssemblies
public import FixedMarkedSinkCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

abbrev FixedMarkedSinkPoolRegionAssembly (P : Type p) (vertices : FiniteListing V) (h : V) (marked : V → Prop) (k : Nat) :=
  Sigma (fun partition : {p : SaturatedPointedPartition V h marked // partitionBlockCount vertices p.val = k} =>
    PartitionMarkedSinkPoolAssembly P partition.val.val (fun root => marked root.val))

abbrev FixedReachableMarkedSinkPoolRegionAssembly (P : Type p) (vertices : FiniteListing V) (h : V) (marked : V → Prop) (k : Nat) :=
  Sigma (fun partition : {p : SaturatedPointedPartition V h marked // partitionBlockCount vertices p.val = k} =>
    PartitionReachableMarkedSinkPoolAssembly P partition.val.val (fun root => marked root.val))

noncomputable def fixedMarkedSinkPoolAssemblyListing (pools : FiniteListing P) (vertices : FiniteListing V)
    (h : V) (marked : V → Prop) (k : Nat) : FiniteListing (FixedMarkedSinkPoolRegionAssembly P vertices h marked k) :=
  sigmaListing (subtypeListing (saturatedPointedPartitionListing vertices h marked)
    (fun partition => partitionBlockCount vertices partition.val = k))
    (fun partition => partitionMarkedSinkPoolAssemblyListing pools vertices partition.val.val (fun root => marked root.val))

noncomputable def fixedReachableMarkedSinkPoolAssemblyListing (pools : FiniteListing P) (vertices : FiniteListing V)
    (h : V) (marked : V → Prop) (k : Nat) : FiniteListing (FixedReachableMarkedSinkPoolRegionAssembly P vertices h marked k) :=
  sigmaListing (subtypeListing (saturatedPointedPartitionListing vertices h marked)
    (fun partition => partitionBlockCount vertices partition.val = k))
    (fun partition => partitionReachableMarkedSinkPoolAssemblyListing pools vertices partition.val.val (fun root => marked root.val))

noncomputable def fixedMarkedSinkPoolAssemblyCount (pools : FiniteListing P) (vertices : FiniteListing V)
    (h : V) (marked : V → Prop) (k : Nat) : Int :=
  ((fixedMarkedSinkPoolAssemblyListing pools vertices h marked k).elements.map
    (fun assembly => markedPartitionSign vertices assembly.fst.val.val marked)).sum

noncomputable def fixedReachableMarkedSinkPoolAssemblyCount (pools : FiniteListing P) (vertices : FiniteListing V)
    (h : V) (marked : V → Prop) (k : Nat) : Int :=
  ((fixedReachableMarkedSinkPoolAssemblyListing pools vertices h marked k).elements.map
    (fun assembly => markedPartitionSign vertices assembly.fst.val.val marked)).sum

noncomputable def fixedMarkedSinkPoolPartitionWeight (pools : FiniteListing P) (vertices : FiniteListing V)
    {h : V} (marked : V → Prop) (k : Nat) (partition : SaturatedPointedPartition V h marked) : Int :=
  if partitionBlockCount vertices partition.val = k then
    markedPartitionSign vertices partition.val marked *
      (finiteCardinality ⟨partitionMarkedSinkPoolAssemblyListing pools vertices partition.val (fun root => marked root.val)⟩ : Int)
  else 0

noncomputable def fixedReachableMarkedSinkPoolPartitionWeight (pools : FiniteListing P) (vertices : FiniteListing V)
    {h : V} (marked : V → Prop) (k : Nat) (partition : SaturatedPointedPartition V h marked) : Int :=
  if partitionBlockCount vertices partition.val = k then
    markedPartitionSign vertices partition.val marked *
      (finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing pools vertices partition.val (fun root => marked root.val)⟩ : Int)
  else 0

theorem fixed_marked_sink_pool_partition_sum (pools : FiniteListing P) (vertices : FiniteListing V)
    (h : V) (marked : V → Prop) (k : Nat) :
    fixedMarkedSinkPoolAssemblyCount pools vertices h marked k =
      ((saturatedPointedPartitionListing vertices h marked).elements.map
        (fixedMarkedSinkPoolPartitionWeight pools vertices marked k)).sum := by
  let partitions := subtypeListing (saturatedPointedPartitionListing vertices h marked)
    (fun partition => partitionBlockCount vertices partition.val = k)
  have rows := weighted_sigma_sum_integer partitions
    (fun partition => partitionMarkedSinkPoolAssemblyListing pools vertices partition.val.val (fun root => marked root.val))
    (fun assembly => markedPartitionSign vertices assembly.fst.val.val marked)
  have inner := congrArg List.sum (List.map_congr_left (l := partitions.elements)
    (fun partition _ => finite_listing_constant_integer
      (partitionMarkedSinkPoolAssemblyListing pools vertices partition.val.val (fun root => marked root.val))
      (markedPartitionSign vertices partition.val.val marked)))
  exact rows.trans (inner.trans (weighted_subtype_sum_integer
    (saturatedPointedPartitionListing vertices h marked)
    (fun partition => partitionBlockCount vertices partition.val = k)
    (fun partition => markedPartitionSign vertices partition.val marked *
      (finiteCardinality ⟨partitionMarkedSinkPoolAssemblyListing pools vertices partition.val (fun root => marked root.val)⟩ : Int))))

theorem fixed_reachable_marked_sink_pool_partition_sum (pools : FiniteListing P) (vertices : FiniteListing V)
    (h : V) (marked : V → Prop) (k : Nat) :
    fixedReachableMarkedSinkPoolAssemblyCount pools vertices h marked k =
      ((saturatedPointedPartitionListing vertices h marked).elements.map
        (fixedReachableMarkedSinkPoolPartitionWeight pools vertices marked k)).sum := by
  let partitions := subtypeListing (saturatedPointedPartitionListing vertices h marked)
    (fun partition => partitionBlockCount vertices partition.val = k)
  have rows := weighted_sigma_sum_integer partitions
    (fun partition => partitionReachableMarkedSinkPoolAssemblyListing pools vertices partition.val.val (fun root => marked root.val))
    (fun assembly => markedPartitionSign vertices assembly.fst.val.val marked)
  have inner := congrArg List.sum (List.map_congr_left (l := partitions.elements)
    (fun partition _ => finite_listing_constant_integer
      (partitionReachableMarkedSinkPoolAssemblyListing pools vertices partition.val.val (fun root => marked root.val))
      (markedPartitionSign vertices partition.val.val marked)))
  exact rows.trans (inner.trans (weighted_subtype_sum_integer
    (saturatedPointedPartitionListing vertices h marked)
    (fun partition => partitionBlockCount vertices partition.val = k)
    (fun partition => markedPartitionSign vertices partition.val marked *
      (finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing pools vertices partition.val (fun root => marked root.val)⟩ : Int))))

theorem fixed_marked_sink_pool_assembly_count (pools : FiniteListing P) (vertices : FiniteListing V)
    (h : V) (marked : V → Prop) (k : Nat) :
    fixedMarkedSinkPoolAssemblyCount pools vertices h marked k =
      (2 ^ (pools.elements.length * k) : Nat) * fixedMarkedSinkAssemblyCount vertices h marked k := by
  rw [fixed_marked_sink_pool_partition_sum]
  have terms : ∀ partition : SaturatedPointedPartition V h marked,
      fixedMarkedSinkPoolPartitionWeight pools vertices marked k partition =
        fixedMarkedSinkPartitionWeight vertices marked k partition * (2 ^ (pools.elements.length * k) : Nat) := by
    intro partition
    unfold fixedMarkedSinkPoolPartitionWeight fixedMarkedSinkPartitionWeight
    by_cases same : partitionBlockCount vertices partition.val = k
    · rw [if_pos same, if_pos same,
        partition_marked_sink_pool_assembly_count pools vertices partition.val (fun root => marked root.val), same,
        Int.natCast_mul, Int.mul_assoc]
    · rw [if_neg same, if_neg same, Int.zero_mul]
  rw [congrArg List.sum (List.map_congr_left (fun partition _ => terms partition)), sum_map_mul_right_integer,
    ← fixed_marked_sink_assembly_partition_sum vertices h marked k, Int.mul_comm]

end ReducibleFlow.Formal

