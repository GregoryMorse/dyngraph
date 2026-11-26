module
public import DisjointSourceColorWeights
public import IntegerPairWeightedTagGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def coloredChoiceUnmarkedCount (vertices : FiniteListing V) (choice : UnrootedMarkedPartition V) : Nat :=
  coloredPartitionUnmarkedCount vertices choice.fst choice.snd

noncomputable def coloredChoiceMarkedCount (vertices : FiniteListing V) (choice : UnrootedMarkedPartition V) : Nat :=
  coloredPartitionMarkedCount vertices choice.fst choice.snd

noncomputable def signedColoredChoiceWeight (vertices : FiniteListing V) (ordinary correction : Nat → Int)
    (choice : UnrootedMarkedPartition V) : Int :=
  signedColoredPartitionWeight vertices ordinary correction choice.fst choice.snd

noncomputable def signedColoredAcyclicChoiceWeight (vertices : FiniteListing V) (ordinary correction : Nat → Int)
    (choice : UnrootedMarkedPartition V) : Int :=
  signedColoredChoiceWeight vertices ordinary correction choice *
    (coloredPartitionHeaderNumber vertices choice.fst choice.snd : Int)

theorem colored_choice_count_bounds (vertices : FiniteListing V) (cap : Nat) (bounded : vertices.elements.length < cap)
    (choice : UnrootedMarkedPartition V) :
    coloredChoiceUnmarkedCount vertices choice < cap ∧ coloredChoiceMarkedCount vertices choice < cap := by
  have total := colored_partition_counts_total vertices choice.fst choice.snd
  have count := partition_block_count_bound vertices choice.fst
  unfold coloredChoiceUnmarkedCount coloredChoiceMarkedCount
  omega

theorem signed_colored_choice_coefficient_sum (vertices : FiniteListing V) (ordinary correction : Nat → Int)
    (ku km : Nat) :
    ((unrootedMarkedPartitionListing vertices).elements.map (fun choice =>
      if coloredChoiceUnmarkedCount vertices choice = ku ∧ coloredChoiceMarkedCount vertices choice = km then
        signedColoredChoiceWeight vertices ordinary correction choice else 0)).sum =
      signedColoredPartitionSum vertices ordinary correction ku km := by
  rw [unrootedMarkedPartitionListing, weighted_sigma_sum_integer]
  rfl

theorem signed_colored_acyclic_choice_coefficient_sum (vertices : FiniteListing V) (ordinary correction : Nat → Int)
    (ku km : Nat) :
    ((unrootedMarkedPartitionListing vertices).elements.map (fun choice =>
      if coloredChoiceUnmarkedCount vertices choice = ku ∧ coloredChoiceMarkedCount vertices choice = km then
        signedColoredAcyclicChoiceWeight vertices ordinary correction choice else 0)).sum =
      signedColoredAcyclicInventorySum vertices ordinary correction ku km := by
  rw [unrootedMarkedPartitionListing, weighted_sigma_sum_integer]
  unfold signedColoredAcyclicInventorySum signedColoredAcyclicPartitionCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  apply congrArg List.sum
  apply List.map_congr_left
  intro marked _
  unfold signedColoredPartitionContribution signedColoredAcyclicChoiceWeight
    signedColoredChoiceWeight coloredChoiceUnmarkedCount coloredChoiceMarkedCount
  by_cases hit : coloredPartitionUnmarkedCount vertices partition marked = ku ∧
      coloredPartitionMarkedCount vertices partition marked = km
  · rw [if_pos hit, if_pos hit]
  · rw [if_neg hit, if_neg hit, Int.zero_mul]

theorem signed_colored_choice_weighted_grouping (vertices : FiniteListing V) (ordinary correction : Nat → Int)
    (cap : Nat) (bounded : vertices.elements.length < cap) (value : Nat → Nat → Int) :
    ((unrootedMarkedPartitionListing vertices).elements.map (fun choice =>
      signedColoredChoiceWeight vertices ordinary correction choice *
        value (coloredChoiceUnmarkedCount vertices choice) (coloredChoiceMarkedCount vertices choice))).sum =
      IntPrefixSum cap (fun ku => IntPrefixSum cap (fun km =>
        signedColoredPartitionSum vertices ordinary correction ku km * value ku km)) := by
  refine (integer_pair_weighted_tag_grouping (unrootedMarkedPartitionListing vertices).elements cap cap
    (coloredChoiceUnmarkedCount vertices) (coloredChoiceMarkedCount vertices)
    (fun choice _ => colored_choice_count_bounds vertices cap bounded choice)
    (signedColoredChoiceWeight vertices ordinary correction) value).trans ?_
  apply int_prefix_sum_congr
  intro ku _
  apply int_prefix_sum_congr
  intro km _
  rw [signed_colored_choice_coefficient_sum]

theorem signed_colored_acyclic_choice_weighted_grouping (vertices : FiniteListing V) (ordinary correction : Nat → Int)
    (cap : Nat) (bounded : vertices.elements.length < cap) (value : Nat → Nat → Int) :
    ((unrootedMarkedPartitionListing vertices).elements.map (fun choice =>
      signedColoredAcyclicChoiceWeight vertices ordinary correction choice *
        value (coloredChoiceUnmarkedCount vertices choice) (coloredChoiceMarkedCount vertices choice))).sum =
      IntPrefixSum cap (fun ku => IntPrefixSum cap (fun km =>
        signedColoredAcyclicInventorySum vertices ordinary correction ku km * value ku km)) := by
  refine (integer_pair_weighted_tag_grouping (unrootedMarkedPartitionListing vertices).elements cap cap
    (coloredChoiceUnmarkedCount vertices) (coloredChoiceMarkedCount vertices)
    (fun choice _ => colored_choice_count_bounds vertices cap bounded choice)
    (signedColoredAcyclicChoiceWeight vertices ordinary correction) value).trans ?_
  apply int_prefix_sum_congr
  intro ku _
  apply int_prefix_sum_congr
  intro km _
  rw [signed_colored_acyclic_choice_coefficient_sum]

end ReducibleFlow.Formal

