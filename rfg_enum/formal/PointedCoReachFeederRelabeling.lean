module
public import PointedCoReachPartitionBlockGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u c p q
variable {V : Type u} {C : Type c} {P : Type p} {Q : Type q}

def coPointedPoolFeederLabels {owner : V → C} {exit : C} (labels : LabelIso P Q) :
    LabelIso (CoReachPointedPoolHeaderGraph P owner exit) (CoReachPointedPoolHeaderGraph Q owner exit) where
  forward := fun graph => ⟨reindexReachablePoolFeeders labels graph.val, graph.property⟩
  backward := fun graph => ⟨reindexReachablePoolFeeders labels.symm graph.val, graph.property⟩
  left_inverse := fun graph => Subtype.ext ((reachablePoolFeederLabels labels).left_inverse graph.val)
  right_inverse := fun graph => Subtype.ext ((reachablePoolFeederLabels labels).right_inverse graph.val)

theorem partition_co_reach_pointed_feeder_count {h : V} (first : FiniteListing P) (second : FiniteListing Q)
    (labels : LabelIso P Q) (vertices : FiniteListing V) (partition : PointedPartition V h) (exit : {v // v ≠ h}) :
    finiteCardinality ⟨partitionCoReachPointedAssemblyListing first vertices partition exit⟩ =
      finiteCardinality ⟨partitionCoReachPointedAssemblyListing second vertices partition exit⟩ := by
  rw [partition_co_reach_pointed_assembly_count first vertices partition exit,
    partition_co_reach_pointed_assembly_count second vertices partition exit]
  apply congrArg (fun count => blockWeight StrongRootNumber vertices partition * count)
  let iso := coPointedPoolFeederLabels (owner := regionAssemblyHeaderOwner partition)
    (exit := regionAssemblyHeaderOwner partition exit) labels
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

theorem co_reach_pointed_partition_sum_by_both_sizes (pools : FiniteListing P)
    (vertices : FiniteListing V) (h : V) (exit : {v // v ≠ h}) (k : Nat) :
    ((pointedPartitionListing vertices h).elements.map (fun partition =>
      if partitionBlockCount vertices partition = k then
        (finiteCardinality ⟨partitionCoReachPointedAssemblyListing pools vertices partition exit⟩ : Int) else 0)).sum =
      (RegionCoReachPointedAssemblyNumber pools.elements.length (vertices.elements.length - 1) k : Int) := by
  have reindex := congrArg List.sum (List.map_congr_left (l := (pointedPartitionListing vertices h).elements)
    (fun partition _ => show
      (if partitionBlockCount vertices partition = k then
        (finiteCardinality ⟨partitionCoReachPointedAssemblyListing pools vertices partition exit⟩ : Int) else 0) =
      (if partitionBlockCount vertices partition = k then
        (finiteCardinality ⟨partitionCoReachPointedAssemblyListing (finListing pools.elements.length) vertices partition exit⟩ : Int) else 0) from by
      rw [partition_co_reach_pointed_feeder_count pools (finListing pools.elements.length)
        (listingLabelIso pools) vertices partition exit]))
  exact reindex.trans (co_reach_pointed_partition_sum_integer pools.elements.length vertices h exit k)

theorem co_reach_pointed_partition_total_by_both_sizes (pools : FiniteListing P)
    (vertices : FiniteListing V) (h : V) (exit : {v // v ≠ h}) :
    ((pointedPartitionListing vertices h).elements.map (fun partition =>
      (finiteCardinality ⟨partitionCoReachPointedAssemblyListing pools vertices partition exit⟩ : Int))).sum =
      IntPrefixSum vertices.elements.length (fun k =>
        (RegionCoReachPointedAssemblyNumber pools.elements.length (vertices.elements.length - 1) k : Int)) := by
  have reindex := congrArg List.sum (List.map_congr_left (l := (pointedPartitionListing vertices h).elements)
    (fun partition _ => congrArg Int.ofNat (partition_co_reach_pointed_feeder_count pools
      (finListing pools.elements.length) (listingLabelIso pools) vertices partition exit)))
  have grouped := co_reach_pointed_partition_block_grouping pools.elements.length vertices h exit (fun _ => 1)
  simp only [Int.mul_one] at grouped
  exact reindex.trans grouped

end ReducibleFlow.Formal

