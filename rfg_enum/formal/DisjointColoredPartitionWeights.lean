module
public import DisjointPartitionBlockFibers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

open Classical

def disjointSumBlockColors (left : Setoid A) (right : Setoid B)
    (leftColors : Quotient left → Prop) (rightColors : Quotient right → Prop) :
    Quotient (disjointSumSetPartition left right) → Prop :=
  fun block => Sum.elim leftColors rightColors (disjointSumQuotientDecode left right block)

theorem disjoint_sum_block_colors_forward (left : Setoid A) (right : Setoid B)
    (leftColors : Quotient left → Prop) (rightColors : Quotient right → Prop)
    (block : Sum (Quotient left) (Quotient right)) :
    disjointSumBlockColors left right leftColors rightColors
      ((disjointSumQuotientLabels left right).forward block) = Sum.elim leftColors rightColors block :=
  congrArg (Sum.elim leftColors rightColors) ((disjointSumQuotientLabels left right).left_inverse block)

theorem disjoint_colored_partition_marked_count (first : FiniteListing A) (second : FiniteListing B)
    (left : Setoid A) (right : Setoid B) (leftColors : Quotient left → Prop) (rightColors : Quotient right → Prop) :
    coloredPartitionMarkedCount (sumListing first second) (disjointSumSetPartition left right)
      (disjointSumBlockColors left right leftColors rightColors) =
        coloredPartitionMarkedCount first left leftColors + coloredPartitionMarkedCount second right rightColors := by
  have moved := selection_size_marked_relabel
    (sumListing (quotientListing first left) (quotientListing second right))
    (quotientListing (sumListing first second) (disjointSumSetPartition left right))
    (disjointSumQuotientLabels left right) (Sum.elim leftColors rightColors)
    (disjointSumBlockColors left right leftColors rightColors)
    (fun block => Iff.of_eq (disjoint_sum_block_colors_forward left right leftColors rightColors block))
  exact moved.symm.trans (selection_size_marked_sum _ _ _ _)

theorem disjoint_colored_partition_unmarked_count (first : FiniteListing A) (second : FiniteListing B)
    (left : Setoid A) (right : Setoid B) (leftColors : Quotient left → Prop) (rightColors : Quotient right → Prop) :
    coloredPartitionUnmarkedCount (sumListing first second) (disjointSumSetPartition left right)
      (disjointSumBlockColors left right leftColors rightColors) =
        coloredPartitionUnmarkedCount first left leftColors + coloredPartitionUnmarkedCount second right rightColors := by
  have marks (block : Sum (Quotient left) (Quotient right)) :
      (¬ disjointSumBlockColors left right leftColors rightColors
        ((disjointSumQuotientLabels left right).forward block)) ↔
          Sum.elim (fun C => ¬ leftColors C) (fun C => ¬ rightColors C) block := by
    rw [disjoint_sum_block_colors_forward]
    cases block <;> exact Iff.rfl
  have moved := selection_size_marked_relabel
    (sumListing (quotientListing first left) (quotientListing second right))
    (quotientListing (sumListing first second) (disjointSumSetPartition left right))
    (disjointSumQuotientLabels left right)
    (Sum.elim (fun C => ¬ leftColors C) (fun C => ¬ rightColors C))
    (fun C => ¬ disjointSumBlockColors left right leftColors rightColors C) marks
  exact moved.symm.trans (selection_size_marked_sum _ _ _ _)

theorem disjoint_colored_partition_weight (first : FiniteListing A) (second : FiniteListing B)
    (ordinary correction : Nat → Int) (left : Setoid A) (right : Setoid B)
    (leftColors : Quotient left → Prop) (rightColors : Quotient right → Prop) :
    signedColoredPartitionWeight (sumListing first second) ordinary correction (disjointSumSetPartition left right)
      (disjointSumBlockColors left right leftColors rightColors) =
        signedColoredPartitionWeight first ordinary correction left leftColors *
          signedColoredPartitionWeight second ordinary correction right rightColors := by
  let leftWeight := fun C => if leftColors C then correction (partitionBlockListing first left C).elements.length
    else ordinary (partitionBlockListing first left C).elements.length
  let rightWeight := fun C => if rightColors C then correction (partitionBlockListing second right C).elements.length
    else ordinary (partitionBlockListing second right C).elements.length
  let fullWeight := fun C => if disjointSumBlockColors left right leftColors rightColors C then
    correction (partitionBlockListing (sumListing first second) (disjointSumSetPartition left right) C).elements.length
    else ordinary (partitionBlockListing (sumListing first second) (disjointSumSetPartition left right) C).elements.length
  have terms (block : Sum (Quotient left) (Quotient right)) :
      Sum.elim leftWeight rightWeight block = fullWeight ((disjointSumQuotientLabels left right).forward block) := by
    dsimp only [fullWeight]
    rw [disjoint_sum_block_colors_forward]
    cases block with
    | inl C => rw [disjoint_left_partition_block_size]; rfl
    | inr C => rw [disjoint_right_partition_block_size]; rfl
  have moved := weighted_product_relabel_integer
    (sumListing (quotientListing first left) (quotientListing second right))
    (quotientListing (sumListing first second) (disjointSumSetPartition left right))
    (disjointSumQuotientLabels left right) (Sum.elim leftWeight rightWeight) fullWeight terms
  refine moved.symm.trans ?_
  rw [sumListing, List.map_append, List.map_map, List.map_map, List.prod_append]
  rfl

def disjointSumSelectedSources (left : Setoid A) (right : Setoid B) :
    Quotient (disjointSumSetPartition left right) → Prop :=
  disjointSumBlockColors left right (fun _ => True) (fun _ => False)

theorem disjoint_sum_selected_source_count (first : FiniteListing A) (second : FiniteListing B)
    (left : Setoid A) (right : Setoid B) :
    selectionSize (quotientListing (sumListing first second) (disjointSumSetPartition left right)).elements
      (disjointSumSelectedSources left right) = (quotientListing first left).elements.length := by
  have moved := disjoint_colored_partition_marked_count first second left right (fun _ => True) (fun _ => False)
  change _ = selectionSize (quotientListing first left).elements (fun _ => True) +
    selectionSize (quotientListing second right).elements (fun _ => False) at moved
  have full : ((quotientListing first left).elements.filter (fun _ => true)) =
      (quotientListing first left).elements := List.filter_eq_self.mpr (fun _ _ => rfl)
  have empty : ((quotientListing second right).elements.filter (fun _ => false)) = [] :=
    List.filter_eq_nil_iff.mpr (fun _ _ => by simp)
  unfold selectionSize at moved
  simp only [decide_true, decide_false, full, empty, List.length_nil, Nat.add_zero] at moved
  exact moved

theorem disjoint_sum_union_source_marks (left : Setoid A) (right : Setoid B)
    (leftColors : Quotient left → Prop) (rightColors : Quotient right → Prop) :
    unionSourceMarks (disjointSumBlockColors left right leftColors rightColors)
      (disjointSumSelectedSources left right) = disjointSumSourceMarks left right rightColors := by
  funext block
  induction block using Quotient.inductionOn with
  | h vertex =>
    cases vertex with
    | inl a => exact propext ⟨fun _ => True.intro, fun _ => Or.inr True.intro⟩
    | inr b => exact propext ⟨fun hit => hit.elim id False.elim, Or.inl⟩

end ReducibleFlow.Formal

