module
public import SignedColoredSourceRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

open Classical

noncomputable def disjointSourceColorWeight (first : FiniteListing A) (second : FiniteListing B)
    (ordinary correction : Nat → Int) (ku km : Nat) (left : Setoid A) (right : Setoid B)
    (leftColors : Quotient left → Prop) (rightColors : Quotient right → Prop) : Int :=
  if coloredPartitionUnmarkedCount first left leftColors + coloredPartitionUnmarkedCount second right rightColors = ku ∧
      coloredPartitionMarkedCount first left leftColors + coloredPartitionMarkedCount second right rightColors = km then
    signedColoredPartitionWeight first ordinary correction left leftColors *
      signedColoredPartitionWeight second ordinary correction right rightColors *
      (coloredPartitionHeaderNumber second right rightColors : Int) *
      (2 ^ (first.elements.length * coloredPartitionUnmarkedCount second right rightColors) : Nat)
  else 0

theorem disjoint_source_color_weight_exact (first : FiniteListing A) (second : FiniteListing B)
    (ordinary correction : Nat → Int) (ku km : Nat) (left : Setoid A) (right : Setoid B)
    (leftColors : Quotient left → Prop) (rightColors : Quotient right → Prop) :
    signedColoredPartitionContribution (sumListing first second) ordinary correction ku km
        (disjointSumSetPartition left right) (disjointSumBlockColors left right leftColors rightColors) *
      (coloredPartitionHeaderNumber (sumListing first second) (disjointSumSetPartition left right)
        (unionSourceMarks (disjointSumBlockColors left right leftColors rightColors)
          (disjointSumSelectedSources left right)) : Int) =
      disjointSourceColorWeight first second ordinary correction ku km left right leftColors rightColors := by
  unfold signedColoredPartitionContribution disjointSourceColorWeight
  rw [disjoint_colored_partition_unmarked_count, disjoint_colored_partition_marked_count,
    disjoint_sum_union_source_marks, disjoint_sum_source_header_factor, Int.natCast_mul]
  by_cases hit : coloredPartitionUnmarkedCount first left leftColors + coloredPartitionUnmarkedCount second right rightColors = ku ∧
      coloredPartitionMarkedCount first left leftColors + coloredPartitionMarkedCount second right rightColors = km
  · rw [if_pos hit, if_pos hit, disjoint_colored_partition_weight, ← Int.mul_assoc]
  · rw [if_neg hit, if_neg hit, Int.zero_mul]

theorem disjoint_source_color_partition_term (first : FiniteListing A) (second : FiniteListing B)
    (ordinary correction : Nat → Int) (ku km : Nat) (left : Setoid A) (right : Setoid B) :
    signedColoredSourcePartitionTerm (sumListing first second) ordinary correction ku km
      (disjointSumSetPartition left right) (disjointSumSelectedSources left right) =
        nonemptySourceSign (quotientListing first left).elements.length *
          ((productListing
            (predicateListing (quotientListing first left).elements (quotientListing first left).complete)
            (predicateListing (quotientListing second right).elements (quotientListing second right).complete)).elements.map
              (fun pair => disjointSourceColorWeight first second ordinary correction ku km left right pair.fst pair.snd)).sum := by
  let colors : LabelIso (Quotient (disjointSumSetPartition left right) → Prop)
      ((Quotient left → Prop) × (Quotient right → Prop)) :=
    (retainedPredicateLabels (disjointSumQuotientLabels left right)).symm.trans twoColorPredicateLabels
  let weight := fun marked => signedColoredPartitionContribution (sumListing first second) ordinary correction ku km
      (disjointSumSetPartition left right) marked *
    (coloredPartitionHeaderNumber (sumListing first second) (disjointSumSetPartition left right)
      (unionSourceMarks marked (disjointSumSelectedSources left right)) : Int)
  have moved := weighted_sum_relabel_integer
    (predicateListing (quotientListing (sumListing first second) (disjointSumSetPartition left right)).elements
      (quotientListing (sumListing first second) (disjointSumSetPartition left right)).complete)
    (productListing (predicateListing (quotientListing first left).elements (quotientListing first left).complete)
      (predicateListing (quotientListing second right).elements (quotientListing second right).complete))
    colors weight (fun pair => weight (disjointSumBlockColors left right pair.fst pair.snd))
    (fun marked => congrArg weight (colors.left_inverse marked).symm)
  unfold signedColoredSourcePartitionTerm coloredPartitionSourceSign
  rw [disjoint_sum_selected_source_count]
  apply congrArg (fun value : Int => nonemptySourceSign (quotientListing first left).elements.length * value)
  refine moved.trans ?_
  exact congrArg List.sum (List.map_congr_left (fun pair _ =>
    disjoint_source_color_weight_exact first second ordinary correction ku km left right pair.fst pair.snd))

end ReducibleFlow.Formal

