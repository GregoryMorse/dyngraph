module
public import ColoredSinkSubsetGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def optionalVertexColor (marked : V → Prop) : Option V → Prop
  | none => False
  | some v => marked v

def optionalMarkedLabels (marked : V → Prop) :
    LabelIso {v : Option V // optionalVertexColor marked v} {v : V // marked v} where
  forward := fun v => match v with
    | ⟨none, impossible⟩ => False.elim impossible
    | ⟨some v, selected⟩ => ⟨v, selected⟩
  backward := fun v => ⟨some v.val, v.property⟩
  left_inverse := by intro ⟨v, selected⟩; cases v <;> first | rfl | exact False.elim selected
  right_inverse := fun _ => rfl

theorem optional_marked_color_count (vertices : FiniteListing V) (marked : V → Prop) :
    (splitSelectedListing (optionListing vertices) (optionalVertexColor marked)).elements.length =
      (splitSelectedListing vertices marked).elements.length :=
  bijection_listing_length _ _ (optionalMarkedLabels marked).forward (optionalMarkedLabels marked).backward
    (optionalMarkedLabels marked).left_inverse (optionalMarkedLabels marked).right_inverse

theorem optional_unmarked_color_count (vertices : FiniteListing V) (marked : V → Prop) :
    (splitComplementListing (optionListing vertices) (optionalVertexColor marked)).elements.length - 1 =
      (splitComplementListing vertices marked).elements.length := by
  have ordinary := subset_and_complement_size vertices marked
  have optional := subset_and_complement_size (optionListing vertices) (optionalVertexColor marked)
  change (splitSelectedListing (optionListing vertices) (optionalVertexColor marked)).elements.length +
    (splitComplementListing (optionListing vertices) (optionalVertexColor marked)).elements.length =
      (optionListing vertices).elements.length at optional
  rw [optional_marked_color_count, option_listing_size] at optional
  change (splitSelectedListing vertices marked).elements.length +
    (splitComplementListing vertices marked).elements.length = vertices.elements.length at ordinary
  omega

def sumRightVertexColor : Sum V W → Prop
  | .inl _ => False
  | .inr _ => True

def sumRightMarkedLabels : LabelIso {v : Sum V W // sumRightVertexColor v} W where
  forward := fun v => match v with
    | ⟨.inl _, impossible⟩ => False.elim impossible
    | ⟨.inr w, _⟩ => w
  backward := fun w => ⟨.inr w, True.intro⟩
  left_inverse := by intro ⟨v, selected⟩; cases v <;> first | rfl | exact False.elim selected
  right_inverse := fun _ => rfl

def sumRightUnmarkedLabels : LabelIso {v : Sum V W // ¬ sumRightVertexColor v} V where
  forward := fun v => match v with
    | ⟨.inl v, _⟩ => v
    | ⟨.inr _, impossible⟩ => False.elim (impossible True.intro)
  backward := fun v => ⟨.inl v, fun impossible => impossible⟩
  left_inverse := by
    intro ⟨v, selected⟩
    cases v with
    | inl _ => rfl
    | inr _ => exact False.elim (selected True.intro)
  right_inverse := fun _ => rfl

theorem sum_right_marked_color_count (first : FiniteListing V) (second : FiniteListing W) :
    (splitSelectedListing (sumListing first second) sumRightVertexColor).elements.length = second.elements.length :=
  bijection_listing_length _ _ sumRightMarkedLabels.forward sumRightMarkedLabels.backward
    sumRightMarkedLabels.left_inverse sumRightMarkedLabels.right_inverse

theorem sum_right_unmarked_color_count (first : FiniteListing V) (second : FiniteListing W) :
    (splitComplementListing (sumListing first second) sumRightVertexColor).elements.length = first.elements.length :=
  bijection_listing_length _ _ sumRightUnmarkedLabels.forward sumRightUnmarkedLabels.backward
    sumRightUnmarkedLabels.left_inverse sumRightUnmarkedLabels.right_inverse

theorem marked_color_listing_size_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (first : V → Prop) (second : W → Prop)
    (colors : ∀ v, second (iso.forward v) ↔ first v) :
    (splitSelectedListing source first).elements.length = (splitSelectedListing target second).elements.length := by
  have size := selection_size_marked_relabel source target iso first second colors
  rw [← selection_size_listing, ← selection_size_listing] at size
  exact size

theorem unmarked_color_listing_size_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (first : V → Prop) (second : W → Prop)
    (colors : ∀ v, second (iso.forward v) ↔ first v) :
    (splitComplementListing source first).elements.length = (splitComplementListing target second).elements.length := by
  exact marked_color_listing_size_relabel source target iso (fun v => ¬ first v) (fun v => ¬ second v)
    (fun v => ⟨fun negative positive => negative ((colors v).mpr positive),
      fun negative positive => negative ((colors v).mp positive)⟩)

end ReducibleFlow.Formal

