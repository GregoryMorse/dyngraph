module
public import SplitCoReachPointedCounts
public import ReachablePartitionReindexing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

noncomputable def pointedPoolPartitionMarkWeight (pools : FiniteListing P) (vertices : FiniteListing V)
    (k : Nat) {h : V} (exit : {v // v ≠ h}) (data : RootMarkedPointedPartition V h) : Int :=
  if partitionBlockCount vertices data.fst = k then
    (finiteCardinality ⟨partitionExactCoReachPointedAssemblyListing pools vertices data.fst exit data.snd⟩ : Int) else 0

theorem region_reachable_pointed_marked_partition_sum (pools : FiniteListing P)
    (vertices : FiniteListing V) (h : V) (exit : {v // v ≠ h}) (k : Nat) :
    (finiteCardinality ⟨regionReachablePoolAssemblyListing pools vertices h k⟩ : Int) =
      ((rootMarkedPartitionListing vertices h).elements.map (pointedPoolPartitionMarkWeight pools vertices k exit)).sum := by
  have counted := cardinality_sigma (selectedPartitionListing vertices h k)
    (fun partition => ⟨partitionReachablePoolAssemblyListing pools vertices partition.val⟩)
    ⟨regionReachablePoolAssemblyListing pools vertices h k⟩
  have cast := congrArg (fun count : Nat => (count : Int)) counted
  rw [← sum_map_nat_cast] at cast
  have filtered := weighted_subtype_sum_integer (pointedPartitionListing vertices h)
    (fun partition => partitionBlockCount vertices partition = k)
    (fun partition => (finiteCardinality ⟨partitionReachablePoolAssemblyListing pools vertices partition⟩ : Int))
  have rows := weighted_sigma_sum_integer (pointedPartitionListing vertices h)
    (fun partition => predicateListing (partitionRootListing vertices partition).elements
      (partitionRootListing vertices partition).complete) (pointedPoolPartitionMarkWeight pools vertices k exit)
  have terms : ∀ partition : PointedPartition V h,
      (((predicateListing (partitionRootListing vertices partition).elements (partitionRootListing vertices partition).complete).elements.map
        (fun marked => pointedPoolPartitionMarkWeight pools vertices k exit ⟨partition, marked⟩)).sum) =
      (if partitionBlockCount vertices partition = k then
        (finiteCardinality ⟨partitionReachablePoolAssemblyListing pools vertices partition⟩ : Int) else 0) := by
    intro partition
    by_cases same : partitionBlockCount vertices partition = k
    · simp only [pointedPoolPartitionMarkWeight, if_pos same]
      exact (sum_map_nat_cast _ _).trans
        (congrArg (fun count : Nat => (count : Int)) (partition_reachable_pointed_exact_mark_sum pools vertices partition exit).symm)
    · simp only [pointedPoolPartitionMarkWeight, if_neg same]
      exact sum_map_zero_integer _
  exact cast.trans (filtered.trans (rows.trans
    (congrArg List.sum (List.map_congr_left (fun partition _ => terms partition)))).symm)

noncomputable def splitPointedPoolPartitionWeight (pools : FiniteListing P) (vertices : FiniteListing V)
    (k : Nat) {h : V} (exit : {v // v ≠ h}) (data : SplitMarkedPartitionData V h) : Int :=
  if member : data.fst.val exit.val then
    let leftBlocks := partitionBlockCount (optionListing (splitSelectedListing vertices data.fst.val)) data.snd.fst
    let rightBlocks := partitionBlockCount (splitComplementListing vertices data.fst.val) data.snd.snd
    if leftBlocks + rightBlocks = k then
      (finiteCardinality ⟨partitionCoReachPointedAssemblyListing pools
        (optionListing (splitSelectedListing vertices data.fst.val)) data.snd.fst ⟨some ⟨exit.val, member⟩, by simp⟩⟩ : Int) *
      (finiteCardinality ⟨partitionReachablePoolAssemblyListing (sumListing pools (splitSelectedListing vertices data.fst.val))
        (splitComplementListing vertices data.fst.val) data.snd.snd⟩ : Int)
    else 0
  else 0

theorem split_pointed_pool_partition_weight_exact (pools : FiniteListing P) (vertices : FiniteListing V)
    (k : Nat) {h : V} (exit : {v // v ≠ h}) (data : SplitMarkedPartitionData V h) :
    pointedPoolPartitionMarkWeight pools vertices k exit (saturatedToMarkedPartition (splitToMarkedSaturated data)) =
      splitPointedPoolPartitionWeight pools vertices k exit data := by
  change (if partitionBlockCount vertices (joinSplitPointedPartition data.snd) = k then
    (finiteCardinality ⟨partitionExactCoReachPointedAssemblyListing pools vertices (joinSplitPointedPartition data.snd)
      exit (fun root => data.fst.val root.val)⟩ : Int) else 0) = _
  rw [split_joined_partition_root_count vertices data.snd]
  by_cases member : data.fst.val exit.val
  · rw [split_exact_co_reach_pointed_assembly_count pools vertices data.snd exit member]
    unfold splitPointedPoolPartitionWeight
    rw [dif_pos member]
    by_cases same : partitionBlockCount (optionListing (splitSelectedListing vertices data.fst.val)) data.snd.fst +
        partitionBlockCount (splitComplementListing vertices data.fst.val) data.snd.snd = k
    · simp only [if_pos same, Int.natCast_mul]
    · simp only [if_neg same]
  · rw [split_exact_co_reach_pointed_assembly_missing_exit_zero pools vertices data.snd exit member]
    unfold splitPointedPoolPartitionWeight
    rw [dif_neg member]
    split <;> rfl

theorem region_reachable_pointed_split_partition_sum (pools : FiniteListing P)
    (vertices : FiniteListing V) (h : V) (exit : {v // v ≠ h}) (k : Nat) :
    (finiteCardinality ⟨regionReachablePoolAssemblyListing pools vertices h k⟩ : Int) =
      ((splitMarkedPartitionListing vertices h).elements.map (splitPointedPoolPartitionWeight pools vertices k exit)).sum := by
  rw [region_reachable_pointed_marked_partition_sum pools vertices h exit k,
    root_marked_saturated_partition_sum vertices h (pointedPoolPartitionMarkWeight pools vertices k exit)]
  have reindex := weighted_sum_relabel_integer (markedSaturatedPartitionListing vertices h)
    (splitMarkedPartitionListing vertices h) (markedSaturatedSplitLabels V h)
    (fun data => pointedPoolPartitionMarkWeight pools vertices k exit (saturatedToMarkedPartition data))
    (fun data => pointedPoolPartitionMarkWeight pools vertices k exit (saturatedToMarkedPartition (splitToMarkedSaturated data)))
    (fun data => congrArg (fun data => pointedPoolPartitionMarkWeight pools vertices k exit (saturatedToMarkedPartition data))
      (marked_saturated_split_roundtrip data).symm)
  exact reindex.trans (congrArg List.sum (List.map_congr_left
    (fun data _ => split_pointed_pool_partition_weight_exact pools vertices k exit data)))

end ReducibleFlow.Formal

