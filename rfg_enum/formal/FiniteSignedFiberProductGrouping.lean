module
public import EquivariantSignedMarkedInventoryFibers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {X : Type u} {Y : Type w} {A : Type v} {B : Type z}

open Classical

theorem integer_mask_sum_decision_independent (source : List X) (condition : X → Prop)
    (first second : ∀ value, Decidable (condition value)) (weight : X → Int) :
    (source.map (fun value => @ite Int (condition value) (first value) (weight value) 0)).sum =
      (source.map (fun value => @ite Int (condition value) (second value) (weight value) 0)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro value _
  by_cases holds : condition value
  · rw [if_pos holds, if_pos holds]
  · rw [if_neg holds, if_neg holds]

theorem weighted_product_tag_fibers_integer (left : FiniteListing X) (right : FiniteListing Y)
    (leftTags : FiniteListing A) (rightTags : FiniteListing B)
    (leftTag : X → A) (rightTag : Y → B) (leftWeight : X → Int) (rightWeight : Y → Int)
    (coefficient : A → B → Int) (leftNumber : A → Int) (rightNumber : B → Int)
    (leftCounts : ∀ tag, (left.elements.map (fun value => if leftTag value = tag then leftWeight value else 0)).sum = leftNumber tag)
    (rightCounts : ∀ tag, (right.elements.map (fun value => if rightTag value = tag then rightWeight value else 0)).sum = rightNumber tag) :
    ((productListing left right).elements.map (fun pair =>
      leftWeight pair.fst * rightWeight pair.snd * coefficient (leftTag pair.fst) (rightTag pair.snd))).sum =
      (leftTags.elements.map (fun first =>
        (rightTags.elements.map (fun second => leftNumber first * rightNumber second * coefficient first second)).sum)).sum := by
  refine (weighted_product_tag_grouping_integer left right leftTags rightTags leftTag rightTag leftWeight rightWeight coefficient).trans
    (congrArg List.sum (List.map_congr_left ?_))
  intro first _
  apply congrArg List.sum
  apply List.map_congr_left
  intro second _
  rw [leftCounts first, rightCounts second]

end ReducibleFlow.Formal

