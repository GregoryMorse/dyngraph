module
public import SignedColoredRemainderMasks
public import IntegerProductSigmaReindexing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

open Classical

noncomputable def signedColoredSourceJointChoiceWeight (first : FiniteListing A) (second : FiniteListing B)
    (ordinary correction : Nat → Int) (ku km : Nat)
    (pair : UnrootedMarkedPartition A × UnrootedMarkedPartition B) : Int :=
  nonemptySourceSign (coloredChoiceUnmarkedCount first pair.fst + coloredChoiceMarkedCount first pair.fst) *
    signedColoredChoiceWeight first ordinary correction pair.fst *
      (if coloredChoiceUnmarkedCount first pair.fst + coloredChoiceUnmarkedCount second pair.snd = ku ∧
          coloredChoiceMarkedCount first pair.fst + coloredChoiceMarkedCount second pair.snd = km then
        signedColoredAcyclicChoiceWeight second ordinary correction pair.snd *
          (2 ^ (first.elements.length * coloredChoiceUnmarkedCount second pair.snd) : Nat) else 0)

theorem disjoint_source_color_joint_weight (first : FiniteListing A) (second : FiniteListing B)
    (ordinary correction : Nat → Int) (ku km : Nat) (left : Setoid A) (right : Setoid B)
    (leftColors : Quotient left → Prop) (rightColors : Quotient right → Prop) :
    nonemptySourceSign (quotientListing first left).elements.length *
      disjointSourceColorWeight first second ordinary correction ku km left right leftColors rightColors =
        signedColoredSourceJointChoiceWeight first second ordinary correction ku km
          (⟨left, leftColors⟩, ⟨right, rightColors⟩) := by
  have counts := colored_partition_counts_total first left leftColors
  have total : (quotientListing first left).elements.length =
      coloredPartitionUnmarkedCount first left leftColors + coloredPartitionMarkedCount first left leftColors := by omega
  unfold signedColoredSourceJointChoiceWeight disjointSourceColorWeight
    coloredChoiceUnmarkedCount coloredChoiceMarkedCount signedColoredAcyclicChoiceWeight signedColoredChoiceWeight
  dsimp only
  rw [total]
  by_cases hit : coloredPartitionUnmarkedCount first left leftColors + coloredPartitionUnmarkedCount second right rightColors = ku ∧
      coloredPartitionMarkedCount first left leftColors + coloredPartitionMarkedCount second right rightColors = km
  · rw [if_pos hit, if_pos hit]
    ac_rfl
  · rw [if_neg hit, if_neg hit, Int.mul_zero, Int.mul_zero]

theorem disjoint_source_partition_pair_choice_sum (first : FiniteListing A) (second : FiniteListing B)
    (ordinary correction : Nat → Int) (ku km : Nat) :
    ((productListing (unrootedPartitionListing first) (unrootedPartitionListing second)).elements.map (fun pair =>
      signedColoredSourcePartitionTerm (sumListing first second) ordinary correction ku km
        (disjointSumSetPartition pair.fst pair.snd) (disjointSumSelectedSources pair.fst pair.snd))).sum =
      ((productListing (unrootedMarkedPartitionListing first) (unrootedMarkedPartitionListing second)).elements.map
        (signedColoredSourceJointChoiceWeight first second ordinary correction ku km)).sum := by
  have reindex := weighted_product_sigma_pair_integer_sum (unrootedPartitionListing first) (unrootedPartitionListing second)
    (fun partition => predicateListing (quotientListing first partition).elements (quotientListing first partition).complete)
    (fun partition => predicateListing (quotientListing second partition).elements (quotientListing second partition).complete)
    (signedColoredSourceJointChoiceWeight first second ordinary correction ku km)
  refine Eq.trans ?_ reindex.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  rw [disjoint_source_color_partition_term, ← sum_map_mul_left_integer]
  exact congrArg List.sum (List.map_congr_left (fun colors _ =>
    disjoint_source_color_joint_weight first second ordinary correction ku km pair.fst pair.snd colors.fst colors.snd))

noncomputable def signedColoredSourcePairConvolution (first : FiniteListing A) (second : FiniteListing B)
    (ordinary correction : Nat → Int) (cap ku km : Nat) : Int :=
  IntPrefixSum cap (fun a => IntPrefixSum cap (fun b =>
    signedColoredPartitionSum first ordinary correction a b *
      (nonemptySourceSign (a + b) *
        signedColoredSourceRemainderCoefficient second ordinary correction first.elements.length ku km a b)))

set_option maxHeartbeats 1000000 in
theorem signed_colored_source_pair_grouping (first : FiniteListing A) (second : FiniteListing B)
    (ordinary correction : Nat → Int) (cap ku km : Nat) (firstSize : first.elements.length < cap)
    (secondSize : second.elements.length < cap) (firstBound : ku < cap) (secondBound : km < cap) :
    ((productListing (unrootedMarkedPartitionListing first) (unrootedMarkedPartitionListing second)).elements.map
      (signedColoredSourceJointChoiceWeight first second ordinary correction ku km)).sum =
        signedColoredSourcePairConvolution first second ordinary correction cap ku km := by
  rw [weighted_product_sum_integer]
  have row (choice : UnrootedMarkedPartition A) :
      ((unrootedMarkedPartitionListing second).elements.map (fun other =>
        signedColoredSourceJointChoiceWeight first second ordinary correction ku km (choice, other))).sum =
        signedColoredChoiceWeight first ordinary correction choice *
          (nonemptySourceSign (coloredChoiceUnmarkedCount first choice + coloredChoiceMarkedCount first choice) *
            signedColoredSourceRemainderCoefficient second ordinary correction first.elements.length ku km
              (coloredChoiceUnmarkedCount first choice) (coloredChoiceMarkedCount first choice)) := by
    change ((unrootedMarkedPartitionListing second).elements.map (fun other =>
      (nonemptySourceSign (coloredChoiceUnmarkedCount first choice + coloredChoiceMarkedCount first choice) *
        signedColoredChoiceWeight first ordinary correction choice) *
        (if coloredChoiceUnmarkedCount first choice + coloredChoiceUnmarkedCount second other = ku ∧
            coloredChoiceMarkedCount first choice + coloredChoiceMarkedCount second other = km then
          signedColoredAcyclicChoiceWeight second ordinary correction other *
            (2 ^ (first.elements.length * coloredChoiceUnmarkedCount second other) : Nat) else 0))).sum = _
    rw [sum_map_mul_left_integer (unrootedMarkedPartitionListing second).elements,
      signed_colored_remainder_mask_sum second ordinary correction cap first.elements.length ku km
        (coloredChoiceUnmarkedCount first choice) (coloredChoiceMarkedCount first choice) secondSize firstBound secondBound]
    ac_rfl
  have rows := congrArg List.sum (List.map_congr_left
    (l := (unrootedMarkedPartitionListing first).elements) (fun choice _ => row choice))
  unfold signedColoredSourcePairConvolution
  exact rows.trans (signed_colored_choice_weighted_grouping first ordinary correction cap firstSize
    (fun a b => nonemptySourceSign (a + b) *
      signedColoredSourceRemainderCoefficient second ordinary correction first.elements.length ku km a b))

end ReducibleFlow.Formal

