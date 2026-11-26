module
public import SplitReachablePoolCounts
public import PooledAssemblyRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

noncomputable def pooledPartitionMarkWeight (pools : FiniteListing P) (vertices : FiniteListing V) (k : Nat) {h : V}
    (data : RootMarkedPointedPartition V h) : Int :=
  if partitionBlockCount vertices data.fst = k then
    (finiteCardinality ⟨partitionExactPoolAssemblyListing pools vertices data.fst data.snd⟩ : Int) else 0

theorem region_pool_marked_partition_sum (pools : FiniteListing P) (vertices : FiniteListing V) (h : V) (k : Nat) :
    (finiteCardinality ⟨regionPoolAssemblyListing pools vertices h k⟩ : Int) =
      ((rootMarkedPartitionListing vertices h).elements.map (pooledPartitionMarkWeight pools vertices k)).sum := by
  have counted := cardinality_sigma (selectedPartitionListing vertices h k)
    (fun partition => ⟨partitionPoolAssemblyListing pools vertices partition.val⟩)
    ⟨regionPoolAssemblyListing pools vertices h k⟩
  have cast := congrArg (fun n : Nat => (n : Int)) counted
  rw [← sum_map_nat_cast] at cast
  have filtered := weighted_subtype_sum_integer (pointedPartitionListing vertices h)
    (fun partition => partitionBlockCount vertices partition = k)
    (fun partition => (finiteCardinality ⟨partitionPoolAssemblyListing pools vertices partition⟩ : Int))
  have rows := weighted_sigma_sum_integer (pointedPartitionListing vertices h)
    (fun partition => predicateListing (partitionRootListing vertices partition).elements
      (partitionRootListing vertices partition).complete) (pooledPartitionMarkWeight pools vertices k)
  have terms : ∀ partition : PointedPartition V h,
      (((predicateListing (partitionRootListing vertices partition).elements (partitionRootListing vertices partition).complete).elements.map
        (fun marked => pooledPartitionMarkWeight pools vertices k ⟨partition, marked⟩)).sum) =
      (if partitionBlockCount vertices partition = k then
        (finiteCardinality ⟨partitionPoolAssemblyListing pools vertices partition⟩ : Int) else 0) := by
    intro partition
    by_cases same : partitionBlockCount vertices partition = k
    · simp only [pooledPartitionMarkWeight, if_pos same]
      exact (sum_map_nat_cast _ _).trans
        (congrArg (fun count : Nat => (count : Int)) (partition_pool_assembly_exact_mark_sum pools vertices partition).symm)
    · simp only [pooledPartitionMarkWeight, if_neg same]
      exact sum_map_zero_integer _
  exact cast.trans (filtered.trans (rows.trans
    (congrArg List.sum (List.map_congr_left (fun partition _ => terms partition)))).symm)

noncomputable def splitPooledPartitionWeight (pools : FiniteListing P) (vertices : FiniteListing V) (k : Nat) {h : V}
    (data : SplitMarkedPartitionData V h) : Int :=
  let leftBlocks := partitionBlockCount (optionListing (splitSelectedListing vertices data.fst.val)) data.snd.fst
  let rightBlocks := partitionBlockCount (splitComplementListing vertices data.fst.val) data.snd.snd
  if leftBlocks + rightBlocks = k then
    (finiteCardinality ⟨partitionReachablePoolAssemblyListing pools
      (optionListing (splitSelectedListing vertices data.fst.val)) data.snd.fst⟩ : Int) *
    (finiteCardinality ⟨partitionRegionAssemblyListing (splitComplementListing vertices data.fst.val) data.snd.snd⟩ : Int) *
    (2 ^ (((splitComplementListing vertices data.fst.val).elements.length - 1) * leftBlocks) : Nat)
  else 0

theorem split_pooled_partition_weight_exact (pools : FiniteListing P) (vertices : FiniteListing V) (k : Nat) {h : V}
    (data : SplitMarkedPartitionData V h) :
    pooledPartitionMarkWeight pools vertices k (saturatedToMarkedPartition (splitToMarkedSaturated data)) =
      splitPooledPartitionWeight pools vertices k data := by
  change (if partitionBlockCount vertices (joinSplitPointedPartition data.snd) = k then
    (finiteCardinality ⟨partitionExactPoolAssemblyListing pools vertices (joinSplitPointedPartition data.snd)
      (fun root => data.fst.val root.val)⟩ : Int) else 0) = _
  rw [split_joined_partition_root_count vertices data.snd, split_exact_pool_assembly_count pools vertices data.snd]
  unfold splitPooledPartitionWeight
  by_cases same : partitionBlockCount (optionListing (splitSelectedListing vertices data.fst.val)) data.snd.fst +
      partitionBlockCount (splitComplementListing vertices data.fst.val) data.snd.snd = k
  · simp only [if_pos same, Int.natCast_mul]
  · simp only [if_neg same]

theorem region_pool_split_partition_sum (pools : FiniteListing P) (vertices : FiniteListing V) (h : V) (k : Nat) :
    (finiteCardinality ⟨regionPoolAssemblyListing pools vertices h k⟩ : Int) =
      ((splitMarkedPartitionListing vertices h).elements.map (splitPooledPartitionWeight pools vertices k)).sum := by
  rw [region_pool_marked_partition_sum pools vertices h k,
    root_marked_saturated_partition_sum vertices h (pooledPartitionMarkWeight pools vertices k)]
  have reindex := weighted_sum_relabel_integer (markedSaturatedPartitionListing vertices h)
    (splitMarkedPartitionListing vertices h) (markedSaturatedSplitLabels V h)
    (fun data => pooledPartitionMarkWeight pools vertices k (saturatedToMarkedPartition data))
    (fun data => pooledPartitionMarkWeight pools vertices k (saturatedToMarkedPartition (splitToMarkedSaturated data)))
    (fun data => congrArg (fun data => pooledPartitionMarkWeight pools vertices k (saturatedToMarkedPartition data))
      (marked_saturated_split_roundtrip data).symm)
  exact reindex.trans (congrArg List.sum (List.map_congr_left
    (fun data _ => split_pooled_partition_weight_exact pools vertices k data)))

end ReducibleFlow.Formal

