module
public import SignedColoredSourcePairGrouping
public import IntegerSubsetGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem signed_colored_source_support_partition_sum (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) (anchor : V) :
    signedColoredAcyclicInventorySum vertices ordinary correction ku km =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        ((productListing (unrootedPartitionListing (subtypeListing vertices selected))
          (unrootedPartitionListing (subtypeListing vertices (fun v => ¬ selected v)))).elements.map (fun pair =>
            signedColoredSourcePartitionTerm
              (sumListing (subtypeListing vertices selected) (subtypeListing vertices (fun v => ¬ selected v)))
              ordinary correction ku km (disjointSumSetPartition pair.fst pair.snd)
                (disjointSumSelectedSources pair.fst pair.snd))).sum)).sum := by
  rw [signed_colored_source_inventory_marked_partition_sum vertices ordinary correction ku km anchor,
    unrooted_marked_source_split_integer_sum]
  have moved := congrArg List.sum (List.map_congr_left
    (l := (unrootedSourceSplitListing vertices).elements)
    (fun data _ => unrooted_source_split_weight_relabel vertices ordinary correction ku km data))
  refine moved.trans ?_
  unfold unrootedSourceSplitListing
  rw [weighted_sigma_sum_integer]

theorem signed_colored_source_support_convolution_sum (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (cap ku km : Nat) (anchor : V)
    (bounded : vertices.elements.length < cap) (firstBound : ku < cap) (secondBound : km < cap) :
    signedColoredAcyclicInventorySum vertices ordinary correction ku km =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        signedColoredSourcePairConvolution (subtypeListing vertices selected)
          (subtypeListing vertices (fun v => ¬ selected v)) ordinary correction cap ku km)).sum := by
  rw [signed_colored_source_support_partition_sum vertices ordinary correction ku km anchor]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have sizes := subset_and_complement_size vertices selected
  rw [disjoint_source_partition_pair_choice_sum]
  apply signed_colored_source_pair_grouping
  · omega
  · omega
  · exact firstBound
  · exact secondBound

end ReducibleFlow.Formal

