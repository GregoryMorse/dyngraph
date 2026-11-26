module
public import SignedBinaryProductExpansion
public import WeightedIntegerPiSums

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {A : Type u}

theorem filtered_weighted_product_integer (labels : List A) (selected : A → Prop)
    [DecidablePred selected] (weight : A → Int) :
    ((labels.filter (fun a => decide (selected a))).map weight).prod =
      (labels.map (fun a => if selected a then weight a else 1)).prod := by
  induction labels with
  | nil => rfl
  | cons a labels ih => by_cases hit : selected a <;> simp [hit, ih]

theorem weighted_subtype_product_integer (listing : FiniteListing A) (selected : A → Prop)
    [DecidablePred selected] (weight : A → Int) :
    ((subtypeListing listing selected).elements.map (fun a => weight a.val)).prod =
      (listing.elements.map (fun a => if selected a then weight a else 1)).prod := by
  classical
  change ((uniqueList (subtypeVertices selected listing.elements)).map (fun a => weight a.val)).prod = _
  rw [uniqueList_eq_of_nodup (subtypeVertices_nodup selected listing.nodup)]
  have mapped := congrArg (fun labels => (labels.map weight).prod)
    (subtypeVertices_values selected listing.elements)
  rw [List.map_map] at mapped
  exact mapped.trans (filtered_weighted_product_integer listing.elements selected weight)

theorem signed_marked_product_subtype_split (listing : FiniteListing A) (ordinary marked : A → Int)
    (selected : A → Prop) [DecidablePred selected] :
    signedMarkedProduct listing.elements ordinary marked selected =
      ((subtypeListing listing selected).elements.map (fun a => marked a.val)).prod *
        ((subtypeListing listing (fun a => ¬ selected a)).elements.map (fun a => ordinary a.val)).prod := by
  rw [weighted_subtype_product_integer, weighted_subtype_product_integer, ← product_map_mul_integer]
  unfold signedMarkedProduct
  apply congrArg List.prod
  apply List.map_congr_left
  intro a _
  by_cases hit : selected a
  · rw [if_pos hit, if_pos hit, if_neg (fun absent => absent hit), Int.mul_one]
  · rw [if_neg hit, if_neg hit, if_pos hit, Int.one_mul]

end ReducibleFlow.Formal

