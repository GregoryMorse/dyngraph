module
public import SubsetCounting
public import SumCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def markedSubtypeLabels (iso : LabelIso V W) (first : V → Prop) (second : W → Prop)
    (marks : ∀ vertex, second (iso.forward vertex) ↔ first vertex) :
    LabelIso {vertex : V // first vertex} {vertex : W // second vertex} where
  forward := fun vertex => ⟨iso.forward vertex.val, (marks vertex.val).mpr vertex.property⟩
  backward := fun vertex => ⟨iso.backward vertex.val,
    (marks (iso.backward vertex.val)).mp ((iso.right_inverse vertex.val).symm ▸ vertex.property)⟩
  left_inverse := fun vertex => Subtype.ext (iso.left_inverse vertex.val)
  right_inverse := fun vertex => Subtype.ext (iso.right_inverse vertex.val)

theorem selection_size_marked_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (first : V → Prop) (second : W → Prop)
    (marks : ∀ vertex, second (iso.forward vertex) ↔ first vertex) :
    selectionSize source.elements first = selectionSize target.elements second := by
  rw [← selection_size_listing source first, ← selection_size_listing target second]
  let selected := markedSubtypeLabels iso first second marks
  exact bijection_listing_length _ _ selected.forward selected.backward selected.left_inverse selected.right_inverse

def markedSumLabels (first : V → Prop) (second : W → Prop) :
    LabelIso {vertex : Sum V W // Sum.elim first second vertex}
      (Sum {vertex : V // first vertex} {vertex : W // second vertex}) where
  forward := fun vertex => match vertex with
    | ⟨.inl value, mark⟩ => .inl ⟨value, mark⟩
    | ⟨.inr value, mark⟩ => .inr ⟨value, mark⟩
  backward := fun vertex => match vertex with
    | .inl value => ⟨.inl value.val, value.property⟩
    | .inr value => ⟨.inr value.val, value.property⟩
  left_inverse := by intro ⟨vertex, mark⟩; cases vertex <;> rfl
  right_inverse := by intro vertex; cases vertex <;> rfl

theorem selection_size_marked_sum (first : FiniteListing V) (second : FiniteListing W)
    (leftMarks : V → Prop) (rightMarks : W → Prop) :
    selectionSize (sumListing first second).elements (Sum.elim leftMarks rightMarks) =
      selectionSize first.elements leftMarks + selectionSize second.elements rightMarks := by
  rw [← selection_size_listing, ← selection_size_listing first leftMarks, ← selection_size_listing second rightMarks]
  let source := subtypeListing (sumListing first second) (Sum.elim leftMarks rightMarks)
  let target := sumListing (subtypeListing first leftMarks) (subtypeListing second rightMarks)
  let iso := markedSumLabels leftMarks rightMarks
  have same := bijection_listing_length source target iso.forward iso.backward iso.left_inverse iso.right_inverse
  exact same.trans (by simp only [target, sumListing, List.length_append, List.length_map])

end ReducibleFlow.Formal

