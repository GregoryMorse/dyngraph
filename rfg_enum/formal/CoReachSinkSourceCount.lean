module
public import CoReachSinkPartitionBlockGrouping
public import CoReachSinkFeederRelabeling
public import SourceCoReachSinkBijection
public import FreshSinkSourceBijection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem source_co_reach_sink_block_sum (vertices : FiniteListing V) (h : V) :
    (finiteCardinality ⟨strongRootedGraphListing vertices h⟩ : Int) =
      IntPrefixSum vertices.elements.length (fun k =>
        (RegionCoReachSinkAssemblyNumber 1 (vertices.elements.length - 1) k : Int)) := by
  have counted := cardinality_sigma (pointedPartitionListing vertices h)
    (fun partition => ⟨partitionCoReachSinkAssemblyListing unitListing vertices partition⟩)
    ⟨sourceCoReachSinkAssemblyListing vertices h⟩
  rw [source_co_reach_sink_assembly_region_count vertices h] at counted
  have cast := congrArg (fun count : Nat => (count : Int)) counted
  rw [← sum_map_nat_cast] at cast
  have poolSize : (finListing 1).elements.length = unitListing.elements.length := fin_listing_length 1
  let labels := equalSizeLabelIso (finListing 1) unitListing poolSize
  have changed := congrArg List.sum (List.map_congr_left (l := (pointedPartitionListing vertices h).elements)
    (fun partition _ => congrArg (fun count : Nat => (count : Int))
      (partition_co_reach_sink_feeder_count unitListing (finListing 1) labels.symm vertices partition)))
  have grouped := co_reach_sink_partition_block_grouping 1 vertices h (fun _ => 1)
  simp only [Int.mul_one] at grouped
  exact cast.trans (changed.trans grouped)

theorem strong_root_number_co_reach_sink_sum (n : Nat) :
    (StrongRootNumber (n + 1) : Int) =
      IntPrefixSum (n + 1) (fun k => (RegionCoReachSinkAssemblyNumber 1 n k : Int)) := by
  have counted := source_co_reach_sink_block_sum (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩
  rw [strong_rooted_graph_count_by_size (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩,
    fin_listing_length, Nat.add_sub_cancel] at counted
  exact counted

theorem fresh_source_sink_co_reach_sum (vertices : FiniteListing V) (h : V)
    (nontrivial : ∃ v, v ≠ h) :
    (finiteCardinality ⟨freshSourceSinkGraphListing vertices h⟩ : Int) =
      2 * IntPrefixSum vertices.elements.length (fun k =>
        (RegionCoReachSinkAssemblyNumber 1 (vertices.elements.length - 1) k : Int)) := by
  rw [fresh_source_sink_graph_count vertices h nontrivial, Int.natCast_mul,
    source_co_reach_sink_block_sum vertices h]
  rfl

end ReducibleFlow.Formal

