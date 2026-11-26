module
public import SignedColoredPartitionAnchor

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem unit_predicate_integer_sum (weight : (Unit → Prop) → Int) :
    ((predicateListing unitListing.elements unitListing.complete).elements.map weight).sum =
      weight (fun _ => False) + weight (fun _ => True) := by
  have entries : (predicateListing unitListing.elements unitListing.complete).elements =
      predicateCandidates unitListing.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup unitListing.nodup)
  rw [entries]
  simp only [unitListing, predicateCandidates, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, List.sum_cons, List.sum_nil, Int.zero_add,
    or_false, and_false, Int.add_comm]

theorem signed_colored_partition_anchor_contribution_unmarked {anchor : V}
    (vertices : FiniteListing V) (ordinary correction : Nat → Int)
    (data : UnrootedAnchorPartitionData V anchor) (suffix : Quotient data.snd → Prop) (ku km : Nat) :
    signedColoredPartitionContribution vertices ordinary correction ku km
        (joinUnrootedAnchorPartition data) (anchorColoredMarking data False suffix) =
      if 0 < ku then ordinary (subtypeListing vertices data.fst.val).elements.length *
        signedColoredPartitionContribution (subtypeListing vertices (fun v => ¬ data.fst.val v))
          ordinary correction (ku - 1) km data.snd suffix else 0 := by
  unfold signedColoredPartitionContribution
  rw [colored_partition_anchor_unmarked_count, colored_partition_anchor_marked_count,
    signed_colored_partition_anchor_weight]
  simp only [if_false, Nat.zero_add]
  by_cases positive : 0 < ku
  · rw [if_pos positive]
    have indices : (1 + coloredPartitionUnmarkedCount
        (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd suffix = ku ∧
        coloredPartitionMarkedCount (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd suffix = km) ↔
      (coloredPartitionUnmarkedCount (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd suffix = ku - 1 ∧
        coloredPartitionMarkedCount (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd suffix = km) := by omega
    by_cases hit : coloredPartitionUnmarkedCount
        (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd suffix = ku - 1 ∧
        coloredPartitionMarkedCount (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd suffix = km
    · rw [if_pos hit, if_pos (indices.mpr hit)]
    · rw [if_neg hit, if_neg (fun found => hit (indices.mp found)), Int.mul_zero]
  · rw [if_neg positive, if_neg (by omega)]

theorem signed_colored_partition_anchor_contribution_marked {anchor : V}
    (vertices : FiniteListing V) (ordinary correction : Nat → Int)
    (data : UnrootedAnchorPartitionData V anchor) (suffix : Quotient data.snd → Prop) (ku km : Nat) :
    signedColoredPartitionContribution vertices ordinary correction ku km
        (joinUnrootedAnchorPartition data) (anchorColoredMarking data True suffix) =
      if 0 < km then correction (subtypeListing vertices data.fst.val).elements.length *
        signedColoredPartitionContribution (subtypeListing vertices (fun v => ¬ data.fst.val v))
          ordinary correction ku (km - 1) data.snd suffix else 0 := by
  unfold signedColoredPartitionContribution
  rw [colored_partition_anchor_unmarked_count, colored_partition_anchor_marked_count,
    signed_colored_partition_anchor_weight]
  simp only [if_true, Nat.zero_add]
  by_cases positive : 0 < km
  · rw [if_pos positive]
    have indices : (coloredPartitionUnmarkedCount
        (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd suffix = ku ∧
        1 + coloredPartitionMarkedCount (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd suffix = km) ↔
      (coloredPartitionUnmarkedCount (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd suffix = ku ∧
        coloredPartitionMarkedCount (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd suffix = km - 1) := by omega
    by_cases hit : coloredPartitionUnmarkedCount
        (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd suffix = ku ∧
        coloredPartitionMarkedCount (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd suffix = km - 1
    · rw [if_pos hit, if_pos (indices.mpr hit)]
    · rw [if_neg hit, if_neg (fun found => hit (indices.mp found)), Int.mul_zero]
  · rw [if_neg positive, if_neg (by omega)]

theorem signed_colored_partition_anchor_color_sum {anchor : V}
    (vertices : FiniteListing V) (ordinary correction : Nat → Int)
    (data : UnrootedAnchorPartitionData V anchor) (ku km : Nat) :
    signedColoredPartitionCoefficient vertices ordinary correction ku km (joinUnrootedAnchorPartition data) =
      ((predicateListing
        (quotientListing (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd).elements
        (quotientListing (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd).complete).elements.map
        (fun suffix =>
          signedColoredPartitionContribution vertices ordinary correction ku km
            (joinUnrootedAnchorPartition data) (anchorColoredMarking data False suffix) +
          signedColoredPartitionContribution vertices ordinary correction ku km
            (joinUnrootedAnchorPartition data) (anchorColoredMarking data True suffix))).sum := by
  let rest := subtypeListing vertices (fun v => ¬ data.fst.val v)
  let colors := predicateListing (quotientListing rest data.snd).elements
    (quotientListing rest data.snd).complete
  let heads := predicateListing unitListing.elements unitListing.complete
  let labels := (retainedPredicateLabels (anchorQuotientLabels data)).trans
    (twoColorPredicateLabels (V := Unit) (W := Quotient data.snd))
  have marking (pair : (Unit → Prop) × (Quotient data.snd → Prop)) :
      labels.backward pair = anchorColoredMarking data (pair.fst ()) pair.snd := by
    funext block
    change Sum.elim pair.fst pair.snd ((anchorQuotientLabels data).forward block) =
      Sum.elim (fun _ => pair.fst ()) pair.snd ((anchorQuotientLabels data).forward block)
    cases (anchorQuotientLabels data).forward block with
    | inl value => cases value; rfl
    | inr _ => rfl
  have moved := weighted_sum_relabel_integer (productListing heads colors)
    (predicateListing (quotientListing vertices (joinUnrootedAnchorPartition data)).elements
      (quotientListing vertices (joinUnrootedAnchorPartition data)).complete) labels.symm
    (fun pair => signedColoredPartitionContribution vertices ordinary correction ku km
      (joinUnrootedAnchorPartition data) (anchorColoredMarking data (pair.fst ()) pair.snd))
    (signedColoredPartitionContribution vertices ordinary correction ku km (joinUnrootedAnchorPartition data))
    (fun pair => congrArg (signedColoredPartitionContribution vertices ordinary correction ku km
      (joinUnrootedAnchorPartition data)) (marking pair).symm)
  refine moved.symm.trans ?_
  rw [weighted_product_sum_integer, sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro suffix _
  exact unit_predicate_integer_sum (fun head => signedColoredPartitionContribution vertices ordinary correction ku km
    (joinUnrootedAnchorPartition data) (anchorColoredMarking data (head ()) suffix))

theorem signed_colored_partition_anchor_coefficient {anchor : V}
    (vertices : FiniteListing V) (ordinary correction : Nat → Int)
    (data : UnrootedAnchorPartitionData V anchor) (ku km : Nat) :
    signedColoredPartitionCoefficient vertices ordinary correction ku km (joinUnrootedAnchorPartition data) =
      (if 0 < ku then ordinary (subtypeListing vertices data.fst.val).elements.length *
        signedColoredPartitionCoefficient (subtypeListing vertices (fun v => ¬ data.fst.val v))
          ordinary correction (ku - 1) km data.snd else 0) +
      (if 0 < km then correction (subtypeListing vertices data.fst.val).elements.length *
        signedColoredPartitionCoefficient (subtypeListing vertices (fun v => ¬ data.fst.val v))
          ordinary correction ku (km - 1) data.snd else 0) := by
  rw [signed_colored_partition_anchor_color_sum]
  have term (suffix : Quotient data.snd → Prop) :
      signedColoredPartitionContribution vertices ordinary correction ku km
        (joinUnrootedAnchorPartition data) (anchorColoredMarking data False suffix) +
      signedColoredPartitionContribution vertices ordinary correction ku km
        (joinUnrootedAnchorPartition data) (anchorColoredMarking data True suffix) =
      (if 0 < ku then ordinary (subtypeListing vertices data.fst.val).elements.length *
        signedColoredPartitionContribution (subtypeListing vertices (fun v => ¬ data.fst.val v))
          ordinary correction (ku - 1) km data.snd suffix else 0) +
      (if 0 < km then correction (subtypeListing vertices data.fst.val).elements.length *
        signedColoredPartitionContribution (subtypeListing vertices (fun v => ¬ data.fst.val v))
          ordinary correction ku (km - 1) data.snd suffix else 0) := by
    rw [signed_colored_partition_anchor_contribution_unmarked,
      signed_colored_partition_anchor_contribution_marked]
  have terms := congrArg List.sum (List.map_congr_left
    (l := (predicateListing
      (quotientListing (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd).elements
      (quotientListing (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd).complete).elements)
    (fun suffix _ => term suffix))
  refine terms.trans ?_
  rw [sum_map_add_integer]
  by_cases uPositive : 0 < ku <;> by_cases mPositive : 0 < km <;>
    simp only [uPositive, mPositive, if_true, if_false, sum_map_mul_left_integer,
      sum_map_zero_integer, signedColoredPartitionCoefficient]

end ReducibleFlow.Formal

