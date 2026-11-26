module
public import ColoredOptionalCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def twoColorVertexMarks : Sum Unit (Sum V W) → Prop
  | .inl _ => False
  | .inr (.inl _) => False
  | .inr (.inr _) => True

def twoColorMarkedLabels : LabelIso {v : Sum Unit (Sum V W) // twoColorVertexMarks v} W where
  forward := fun v => match v with
    | ⟨.inl _, impossible⟩ => False.elim impossible
    | ⟨.inr (.inl _), impossible⟩ => False.elim impossible
    | ⟨.inr (.inr w), _⟩ => w
  backward := fun w => ⟨.inr (.inr w), True.intro⟩
  left_inverse := by
    intro ⟨v, selected⟩
    cases v with
    | inl _ => exact False.elim selected
    | inr v => cases v with
      | inl _ => exact False.elim selected
      | inr _ => rfl
  right_inverse := fun _ => rfl

def twoColorUnmarkedLabels : LabelIso {v : Sum Unit (Sum V W) // ¬ twoColorVertexMarks v} (Sum Unit V) where
  forward := fun v => match v with
    | ⟨.inl tag, _⟩ => .inl tag
    | ⟨.inr (.inl v), _⟩ => .inr v
    | ⟨.inr (.inr _), impossible⟩ => False.elim (impossible True.intro)
  backward := fun v => match v with
    | .inl tag => ⟨.inl tag, fun impossible => impossible⟩
    | .inr v => ⟨.inr (.inl v), fun impossible => impossible⟩
  left_inverse := by
    intro ⟨v, selected⟩
    cases v with
    | inl _ => rfl
    | inr v => cases v with
      | inl _ => rfl
      | inr _ => exact False.elim (selected True.intro)
  right_inverse := by intro v; cases v <;> rfl

theorem two_color_marked_count (first : FiniteListing V) (second : FiniteListing W) :
    (splitSelectedListing (sumListing unitListing (sumListing first second)) twoColorVertexMarks).elements.length =
      second.elements.length :=
  bijection_listing_length _ _ twoColorMarkedLabels.forward twoColorMarkedLabels.backward
    twoColorMarkedLabels.left_inverse twoColorMarkedLabels.right_inverse

theorem two_color_unmarked_count (first : FiniteListing V) (second : FiniteListing W) :
    (splitComplementListing (sumListing unitListing (sumListing first second)) twoColorVertexMarks).elements.length - 1 =
      first.elements.length := by
  have size := bijection_listing_length
    (splitComplementListing (sumListing unitListing (sumListing first second)) twoColorVertexMarks)
    (sumListing unitListing first) twoColorUnmarkedLabels.forward twoColorUnmarkedLabels.backward
    twoColorUnmarkedLabels.left_inverse twoColorUnmarkedLabels.right_inverse
  rw [size]
  simp only [sumListing, unitListing, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

def twoColorSelectedLabels (first : V → Prop) (second : W → Prop) :
    LabelIso {v : Sum Unit (Sum V W) // (sumNonrootBlock (Sum.elim first second)).val v}
      (Sum {v : V // first v} {w : W // second w}) :=
  (sumNonrootSelectedLabels (Sum.elim first second)).trans (markedSumLabels first second)

theorem two_color_selected_labels_color (first : V → Prop) (second : W → Prop)
    (v : {v : Sum Unit (Sum V W) // (sumNonrootBlock (Sum.elim first second)).val v}) :
    sumRightVertexColor ((twoColorSelectedLabels first second).forward v) ↔ twoColorVertexMarks v.val := by
  rcases v with ⟨v, selected⟩
  cases v with
  | inl _ => exact False.elim selected
  | inr v => cases v <;> exact Iff.rfl

def twoColorComplementLabels (first : V → Prop) (second : W → Prop) :
    LabelIso {v : Sum Unit (Sum V W) // ¬ (sumNonrootBlock (Sum.elim first second)).val v}
      (Sum Unit (Sum {v : V // ¬ first v} {w : W // ¬ second w})) where
  forward := fun v => match v with
    | ⟨.inl tag, _⟩ => .inl tag
    | ⟨.inr (.inl v), absent⟩ => .inr (.inl ⟨v, absent⟩)
    | ⟨.inr (.inr w), absent⟩ => .inr (.inr ⟨w, absent⟩)
  backward := fun v => match v with
    | .inl tag => ⟨.inl tag, fun impossible => impossible⟩
    | .inr (.inl v) => ⟨.inr (.inl v.val), v.property⟩
    | .inr (.inr w) => ⟨.inr (.inr w.val), w.property⟩
  left_inverse := by
    intro ⟨v, absent⟩
    cases v with
    | inl _ => rfl
    | inr v => cases v <;> rfl
  right_inverse := by
    intro v
    cases v with
    | inl _ => rfl
    | inr v => cases v <;> rfl

theorem two_color_complement_labels_color (first : V → Prop) (second : W → Prop)
    (v : {v : Sum Unit (Sum V W) // ¬ (sumNonrootBlock (Sum.elim first second)).val v}) :
    twoColorVertexMarks ((twoColorComplementLabels first second).forward v) ↔ twoColorVertexMarks v.val := by
  rcases v with ⟨v, absent⟩
  cases v with
  | inl _ => exact Iff.rfl
  | inr v => cases v <;> exact Iff.rfl

theorem two_color_selected_size (firstVertices : FiniteListing V) (secondVertices : FiniteListing W)
    (first : V → Prop) (second : W → Prop) :
    (splitSelectedListing (sumListing unitListing (sumListing firstVertices secondVertices))
      (sumNonrootBlock (Sum.elim first second)).val).elements.length =
        (splitSelectedListing firstVertices first).elements.length +
        (splitSelectedListing secondVertices second).elements.length := by
  have same := bijection_listing_length
    (splitSelectedListing (sumListing unitListing (sumListing firstVertices secondVertices))
      (sumNonrootBlock (Sum.elim first second)).val)
    (sumListing (splitSelectedListing firstVertices first) (splitSelectedListing secondVertices second))
    (twoColorSelectedLabels first second).forward (twoColorSelectedLabels first second).backward
    (twoColorSelectedLabels first second).left_inverse (twoColorSelectedLabels first second).right_inverse
  exact same.trans (by simp only [sumListing, List.length_append, List.length_map])

theorem two_color_selected_marked_count (firstVertices : FiniteListing V) (secondVertices : FiniteListing W)
    (first : V → Prop) (second : W → Prop) :
    (splitSelectedListing
      (optionListing (splitSelectedListing (sumListing unitListing (sumListing firstVertices secondVertices))
        (sumNonrootBlock (Sum.elim first second)).val)) (splitSelectedVertexColor twoColorVertexMarks)).elements.length =
      (splitSelectedListing secondVertices second).elements.length := by
  have colors : splitSelectedVertexColor (selected := (sumNonrootBlock (Sum.elim first second)).val)
      twoColorVertexMarks = optionalVertexColor
        (fun v : {v : Sum Unit (Sum V W) // (sumNonrootBlock (Sum.elim first second)).val v} =>
          twoColorVertexMarks v.val) := by
    funext v
    cases v <;> rfl
  rw [colors]
  rw [optional_marked_color_count]
  exact (marked_color_listing_size_relabel _ _ (twoColorSelectedLabels first second)
    (fun v => twoColorVertexMarks v.val) sumRightVertexColor (two_color_selected_labels_color first second)).trans
    (sum_right_marked_color_count (splitSelectedListing firstVertices first) (splitSelectedListing secondVertices second))

theorem two_color_selected_unmarked_count (firstVertices : FiniteListing V) (secondVertices : FiniteListing W)
    (first : V → Prop) (second : W → Prop) :
    (splitComplementListing
      (optionListing (splitSelectedListing (sumListing unitListing (sumListing firstVertices secondVertices))
        (sumNonrootBlock (Sum.elim first second)).val)) (splitSelectedVertexColor twoColorVertexMarks)).elements.length - 1 =
      (splitSelectedListing firstVertices first).elements.length := by
  have colors : splitSelectedVertexColor (selected := (sumNonrootBlock (Sum.elim first second)).val)
      twoColorVertexMarks = optionalVertexColor
        (fun v : {v : Sum Unit (Sum V W) // (sumNonrootBlock (Sum.elim first second)).val v} =>
          twoColorVertexMarks v.val) := by
    funext v
    cases v <;> rfl
  rw [colors]
  rw [optional_unmarked_color_count]
  exact (unmarked_color_listing_size_relabel _ _ (twoColorSelectedLabels first second)
    (fun v => twoColorVertexMarks v.val) sumRightVertexColor (two_color_selected_labels_color first second)).trans
    (sum_right_unmarked_color_count (splitSelectedListing firstVertices first) (splitSelectedListing secondVertices second))

theorem two_color_complement_marked_count (firstVertices : FiniteListing V) (secondVertices : FiniteListing W)
    (first : V → Prop) (second : W → Prop) :
    (splitSelectedListing
      (splitComplementListing (sumListing unitListing (sumListing firstVertices secondVertices))
        (sumNonrootBlock (Sum.elim first second)).val) (splitComplementVertexColor twoColorVertexMarks)).elements.length =
      (splitComplementListing secondVertices second).elements.length :=
  (marked_color_listing_size_relabel _ _ (twoColorComplementLabels first second)
    (fun v => twoColorVertexMarks v.val) twoColorVertexMarks (two_color_complement_labels_color first second)).trans
    (two_color_marked_count (splitComplementListing firstVertices first) (splitComplementListing secondVertices second))

theorem two_color_complement_unmarked_count (firstVertices : FiniteListing V) (secondVertices : FiniteListing W)
    (first : V → Prop) (second : W → Prop) :
    (splitComplementListing
      (splitComplementListing (sumListing unitListing (sumListing firstVertices secondVertices))
        (sumNonrootBlock (Sum.elim first second)).val) (splitComplementVertexColor twoColorVertexMarks)).elements.length - 1 =
      (splitComplementListing firstVertices first).elements.length :=
  (congrArg (fun size => size - 1) (unmarked_color_listing_size_relabel _ _ (twoColorComplementLabels first second)
    (fun v => twoColorVertexMarks v.val) twoColorVertexMarks (two_color_complement_labels_color first second))).trans
    (two_color_unmarked_count (splitComplementListing firstVertices first) (splitComplementListing secondVertices second))

end ReducibleFlow.Formal

