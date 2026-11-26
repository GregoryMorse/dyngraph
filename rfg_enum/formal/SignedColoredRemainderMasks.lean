module
public import SignedColoredChoiceGrouping
public import IntegerAddedPairMasks

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def signedColoredSourceRemainderCoefficient (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (s ku km a b : Nat) : Int :=
  if a ≤ ku ∧ b ≤ km then
    signedColoredAcyclicInventorySum vertices ordinary correction (ku - a) (km - b) *
      (2 ^ (s * (ku - a)) : Nat)
  else 0

theorem signed_colored_remainder_mask_sum (vertices : FiniteListing V) (ordinary correction : Nat → Int)
    (cap s ku km a b : Nat) (bounded : vertices.elements.length < cap) (firstBound : ku < cap) (secondBound : km < cap) :
    ((unrootedMarkedPartitionListing vertices).elements.map (fun choice =>
      if a + coloredChoiceUnmarkedCount vertices choice = ku ∧ b + coloredChoiceMarkedCount vertices choice = km then
        signedColoredAcyclicChoiceWeight vertices ordinary correction choice *
          (2 ^ (s * coloredChoiceUnmarkedCount vertices choice) : Nat) else 0)).sum =
        signedColoredSourceRemainderCoefficient vertices ordinary correction s ku km a b := by
  let value : Nat → Nat → Int := fun c d =>
    if a + c = ku ∧ b + d = km then ((2 ^ (s * c) : Nat) : Int) else 0
  have points := congrArg List.sum (List.map_congr_left
    (l := (unrootedMarkedPartitionListing vertices).elements)
    (fun choice _ => (show (if a + coloredChoiceUnmarkedCount vertices choice = ku ∧
        b + coloredChoiceMarkedCount vertices choice = km then
          signedColoredAcyclicChoiceWeight vertices ordinary correction choice *
            (2 ^ (s * coloredChoiceUnmarkedCount vertices choice) : Nat) else 0) =
        signedColoredAcyclicChoiceWeight vertices ordinary correction choice *
          value (coloredChoiceUnmarkedCount vertices choice) (coloredChoiceMarkedCount vertices choice) from by
      dsimp only [value]
      by_cases hit : a + coloredChoiceUnmarkedCount vertices choice = ku ∧ b + coloredChoiceMarkedCount vertices choice = km
      · rw [if_pos hit, if_pos hit]
      · rw [if_neg hit, if_neg hit, Int.mul_zero])))
  rw [points, signed_colored_acyclic_choice_weighted_grouping vertices ordinary correction cap bounded]
  have rows (c d : Nat) : signedColoredAcyclicInventorySum vertices ordinary correction c d * value c d =
      if a + c = ku ∧ b + d = km then
        signedColoredAcyclicInventorySum vertices ordinary correction c d * (2 ^ (s * c) : Nat) else 0 := by
    dsimp only [value]
    by_cases hit : a + c = ku ∧ b + d = km
    · rw [if_pos hit, if_pos hit]
    · rw [if_neg hit, if_neg hit, Int.mul_zero]
  have converted := int_prefix_sum_congr cap _ _ (fun c _ => int_prefix_sum_congr cap _ _ (fun d _ => rows c d))
  exact converted.trans (int_prefix_added_pair_mask cap ku km a b firstBound secondBound
    (fun c d => signedColoredAcyclicInventorySum vertices ordinary correction c d * (2 ^ (s * c) : Nat)))

end ReducibleFlow.Formal

