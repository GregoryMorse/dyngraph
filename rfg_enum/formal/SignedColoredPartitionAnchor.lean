module
public import SignedColoredPartitionInventory

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def anchorColoredMarking {anchor : V}
    (data : UnrootedAnchorPartitionData V anchor) (head : Prop)
    (suffix : Quotient data.snd → Prop) : Quotient (joinUnrootedAnchorPartition data) → Prop :=
  fun block => Sum.elim (fun _ => head) suffix ((anchorQuotientLabels data).forward block)

theorem anchor_colored_marking_backward {anchor : V}
    (data : UnrootedAnchorPartitionData V anchor) (head : Prop)
    (suffix : Quotient data.snd → Prop) (block : Sum Unit (Quotient data.snd)) :
    anchorColoredMarking data head suffix ((anchorQuotientLabels data).backward block) =
      Sum.elim (fun _ => head) suffix block := by
  unfold anchorColoredMarking
  rw [(anchorQuotientLabels data).right_inverse]

theorem selection_size_unit_predicate (selected : Unit → Prop) :
    selectionSize unitListing.elements selected = if selected () then 1 else 0 := by
  unfold selectionSize unitListing
  by_cases hit : selected () <;> simp [hit]

theorem colored_partition_anchor_marked_count {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (head : Prop)
    (suffix : Quotient data.snd → Prop) :
    coloredPartitionMarkedCount vertices (joinUnrootedAnchorPartition data)
        (anchorColoredMarking data head suffix) =
      (if head then 1 else 0) + coloredPartitionMarkedCount
        (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd suffix := by
  let rest := subtypeListing vertices (fun v => ¬ data.fst.val v)
  have moved := selection_size_marked_relabel
    (quotientListing vertices (joinUnrootedAnchorPartition data))
    (sumListing unitListing (quotientListing rest data.snd)) (anchorQuotientLabels data)
    (anchorColoredMarking data head suffix) (Sum.elim (fun _ => head) suffix)
    (fun _ => Iff.rfl)
  unfold coloredPartitionMarkedCount
  rw [moved, selection_size_marked_sum, selection_size_unit_predicate]

theorem colored_partition_anchor_unmarked_count {anchor : V} (vertices : FiniteListing V)
    (data : UnrootedAnchorPartitionData V anchor) (head : Prop)
    (suffix : Quotient data.snd → Prop) :
    coloredPartitionUnmarkedCount vertices (joinUnrootedAnchorPartition data)
        (anchorColoredMarking data head suffix) =
      (if head then 0 else 1) + coloredPartitionUnmarkedCount
        (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd suffix := by
  let rest := subtypeListing vertices (fun v => ¬ data.fst.val v)
  have moved := selection_size_marked_relabel
    (quotientListing vertices (joinUnrootedAnchorPartition data))
    (sumListing unitListing (quotientListing rest data.snd)) (anchorQuotientLabels data)
    (fun block => ¬ anchorColoredMarking data head suffix block)
    (Sum.elim (fun _ => ¬ head) (fun block => ¬ suffix block)) (by
      intro block
      unfold anchorColoredMarking
      cases (anchorQuotientLabels data).forward block <;> rfl)
  unfold coloredPartitionUnmarkedCount
  rw [moved, selection_size_marked_sum, selection_size_unit_predicate]
  by_cases selected : head <;> simp only [selected, not_true_eq_false, not_false_eq_true,
    if_true, if_false] <;> rfl

theorem signed_colored_partition_anchor_weight {anchor : V} (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (data : UnrootedAnchorPartitionData V anchor)
    (head : Prop) (suffix : Quotient data.snd → Prop) :
    signedColoredPartitionWeight vertices ordinary correction (joinUnrootedAnchorPartition data)
        (anchorColoredMarking data head suffix) =
      (if head then correction (subtypeListing vertices data.fst.val).elements.length
       else ordinary (subtypeListing vertices data.fst.val).elements.length) *
        signedColoredPartitionWeight (subtypeListing vertices (fun v => ¬ data.fst.val v))
          ordinary correction data.snd suffix := by
  let rest := subtypeListing vertices (fun v => ¬ data.fst.val v)
  let factor : Sum Unit (Quotient data.snd) → Int := fun block => match block with
    | .inl _ => if head then correction (subtypeListing vertices data.fst.val).elements.length
        else ordinary (subtypeListing vertices data.fst.val).elements.length
    | .inr block => if suffix block then correction (partitionBlockListing rest data.snd block).elements.length
        else ordinary (partitionBlockListing rest data.snd block).elements.length
  have moved := weighted_product_relabel_integer
    (sumListing unitListing (quotientListing rest data.snd))
    (quotientListing vertices (joinUnrootedAnchorPartition data)) (anchorQuotientLabels data).symm
    factor (fun block =>
      if anchorColoredMarking data head suffix block then
        correction (partitionBlockListing vertices (joinUnrootedAnchorPartition data) block).elements.length
      else ordinary (partitionBlockListing vertices (joinUnrootedAnchorPartition data) block).elements.length) (by
      intro block
      change factor block = if anchorColoredMarking data head suffix
        ((anchorQuotientLabels data).backward block) then _ else _
      rw [anchor_colored_marking_backward]
      cases block with
      | inl value =>
        cases value
        have size := bijection_listing_length
          (partitionBlockListing vertices (joinUnrootedAnchorPartition data) (Quotient.mk _ anchor))
          (subtypeListing vertices data.fst.val) (anchorBlockFiberLabels data).forward
          (anchorBlockFiberLabels data).backward (anchorBlockFiberLabels data).left_inverse
          (anchorBlockFiberLabels data).right_inverse
        change (if head then correction (subtypeListing vertices data.fst.val).elements.length
          else ordinary (subtypeListing vertices data.fst.val).elements.length) =
          if head then correction
            (partitionBlockListing vertices (joinUnrootedAnchorPartition data) (Quotient.mk _ anchor)).elements.length
          else ordinary
            (partitionBlockListing vertices (joinUnrootedAnchorPartition data) (Quotient.mk _ anchor)).elements.length
        rw [size]
      | inr block =>
        have size := bijection_listing_length (partitionBlockListing rest data.snd block)
          (partitionBlockListing vertices (joinUnrootedAnchorPartition data) (anchorComplementQuotient data block))
          (anchorComplementFiberLabels data block).forward (anchorComplementFiberLabels data block).backward
          (anchorComplementFiberLabels data block).left_inverse (anchorComplementFiberLabels data block).right_inverse
        change (if suffix block then correction _ else ordinary _) =
          if suffix block then correction _ else ordinary _
        rw [size]
        rfl)
  symm
  simpa only [sumListing, unitListing, List.map_append, List.map_map, List.map_cons,
    List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, Int.mul_one,
    factor, Function.comp_def, signedColoredPartitionWeight, rest] using moved

end ReducibleFlow.Formal

