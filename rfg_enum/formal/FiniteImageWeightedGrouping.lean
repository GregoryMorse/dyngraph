module
public import WeightedPiTagGrouping
public import AnchorMassVectorAssembly
public import IntegerSums

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {X : Type u} {Y : Type w} {A : Type v} {B : Type z}

open Classical

abbrev FiniteTagImage (tag : X → A) := {a : A // ∃ x, tag x = a}

def finiteTagImageTag (tag : X → A) (x : X) : FiniteTagImage tag := ⟨tag x, ⟨x, rfl⟩⟩

noncomputable def finiteTagImageListing (source : FiniteListing X) (tag : X → A) :
    FiniteListing (FiniteTagImage tag) :=
  listingFromCover (source.elements.map (finiteTagImageTag tag)) (by
    intro a
    obtain ⟨x, represented⟩ := a.property
    exact List.mem_map.mpr ⟨x, source.complete x, Subtype.ext represented⟩)

theorem finite_tag_image_fiber_cast (source : List X) (tag : X → A) (weight : X → Nat)
    (a : FiniteTagImage tag) :
    (source.map (fun x => if finiteTagImageTag tag x = a then (weight x : Int) else 0)).sum =
      ((source.map (fun x => if tag x = a.val then weight x else 0)).sum : Int) := by
  refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_nat_cast _ _)
  intro x _
  by_cases same : tag x = a.val
  · have sameImage : finiteTagImageTag tag x = a := Subtype.ext same
    rw [if_pos same, if_pos sameImage]
  · have different : finiteTagImageTag tag x ≠ a := fun equal => same (congrArg Subtype.val equal)
    rw [if_neg same, if_neg different]
    rfl

/-- Group independent weighted choices by two finite tags, preserving
the arbitrary interaction coefficient between the tags. -/
theorem weighted_product_tag_grouping_integer (left : FiniteListing X) (right : FiniteListing Y)
    (leftTags : FiniteListing A) (rightTags : FiniteListing B)
    (leftTag : X → A) (rightTag : Y → B) (leftWeight : X → Int) (rightWeight : Y → Int)
    (coefficient : A → B → Int) :
    ((productListing left right).elements.map (fun pair =>
      leftWeight pair.fst * rightWeight pair.snd * coefficient (leftTag pair.fst) (rightTag pair.snd))).sum =
    (leftTags.elements.map (fun a => (rightTags.elements.map (fun b =>
      (left.elements.map (fun x => if leftTag x = a then leftWeight x else 0)).sum *
        (right.elements.map (fun y => if rightTag y = b then rightWeight y else 0)).sum * coefficient a b)).sum)).sum := by
  have rows := weighted_product_sum_integer left right (fun pair =>
    leftWeight pair.fst * rightWeight pair.snd * coefficient (leftTag pair.fst) (rightTag pair.snd))
  have inner : ∀ x,
      (right.elements.map (fun y => leftWeight x * rightWeight y * coefficient (leftTag x) (rightTag y))).sum =
      leftWeight x * (rightTags.elements.map (fun b =>
        (right.elements.map (fun y => if rightTag y = b then rightWeight y else 0)).sum * coefficient (leftTag x) b)).sum := by
    intro x
    have factored := congrArg List.sum (List.map_congr_left (l := right.elements)
      (fun y _ => Int.mul_assoc (leftWeight x) (rightWeight y) (coefficient (leftTag x) (rightTag y))))
    exact factored.trans ((sum_map_mul_left_integer right.elements (leftWeight x)
      (fun y => rightWeight y * coefficient (leftTag x) (rightTag y))).trans
      (congrArg (fun number => leftWeight x * number)
        (weighted_tag_grouping_integer right.elements rightTags rightTag rightWeight (coefficient (leftTag x)))))
  refine rows.trans ((congrArg List.sum (List.map_congr_left (fun x _ => inner x))).trans ?_)
  have outer := weighted_tag_grouping_integer left.elements leftTags leftTag leftWeight (fun a =>
    (rightTags.elements.map (fun b =>
      (right.elements.map (fun y => if rightTag y = b then rightWeight y else 0)).sum * coefficient a b)).sum)
  refine outer.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  refine (sum_map_mul_left_integer rightTags.elements
    (left.elements.map (fun x => if leftTag x = a then leftWeight x else 0)).sum
    (fun b => (right.elements.map (fun y => if rightTag y = b then rightWeight y else 0)).sum * coefficient a b)).symm.trans ?_
  exact congrArg List.sum (List.map_congr_left (fun b _ =>
    (Int.mul_assoc _ _ _).symm))

end ReducibleFlow.Formal

