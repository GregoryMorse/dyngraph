module
public import AnchoredSubsetCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def sumLabelIso {A B C D : Type u} (first : LabelIso A C) (second : LabelIso B D) :
    LabelIso (Sum A B) (Sum C D) where
  forward := fun value => match value with
    | .inl a => .inl (first.forward a)
    | .inr b => .inr (second.forward b)
  backward := fun value => match value with
    | .inl c => .inl (first.backward c)
    | .inr d => .inr (second.backward d)
  left_inverse := by
    intro value
    cases value with
    | inl a => exact congrArg Sum.inl (first.left_inverse a)
    | inr b => exact congrArg Sum.inr (second.left_inverse b)
  right_inverse := by
    intro value
    cases value with
    | inl c => exact congrArg Sum.inl (first.right_inverse c)
    | inr d => exact congrArg Sum.inr (second.right_inverse d)

noncomputable def predicateLabelIso (P : V → Prop) :
    LabelIso V (Sum {v // P v} {v // ¬ P v}) where
  forward := predicateSplit P
  backward := predicateMerge
  left_inverse := predicate_merge_split P
  right_inverse := predicate_split_merge P

/-- A finite permutation carrying one subset to another is constructed
from separate bijections on that subset and its complement. Thus the
label-symmetry premise in the moment identity is itself verified. -/
noncomputable def subsetLabelIso (listing : FiniteListing V) (P Q : V → Prop)
    (same : selectionSize listing.elements P = selectionSize listing.elements Q) : LabelIso V V := by
  let first := subtypeListing listing P
  let second := subtypeListing listing Q
  let firstNot := subtypeListing listing (fun v => ¬ P v)
  let secondNot := subtypeListing listing (fun v => ¬ Q v)
  have selectedSame : first.elements.length = second.elements.length :=
    (selection_size_listing listing P).trans (same.trans (selection_size_listing listing Q).symm)
  have complementSame : firstNot.elements.length = secondNot.elements.length := by
    have leftCount := subset_and_complement_size listing P
    have rightCount := subset_and_complement_size listing Q
    change first.elements.length + firstNot.elements.length = listing.elements.length at leftCount
    change second.elements.length + secondNot.elements.length = listing.elements.length at rightCount
    omega
  exact (predicateLabelIso P).trans ((sumLabelIso
    (equalSizeLabelIso first second selectedSame)
    (equalSizeLabelIso firstNot secondNot complementSame)).trans (predicateLabelIso Q).symm)

theorem subset_label_iso_selected (listing : FiniteListing V) (P Q : V → Prop)
    (same : selectionSize listing.elements P = selectionSize listing.elements Q) (v : V) :
    Q ((subsetLabelIso listing P Q same).forward v) ↔ P v := by
  classical
  unfold subsetLabelIso LabelIso.trans predicateLabelIso predicateSplit sumLabelIso LabelIso.symm
  by_cases selected : P v
  · simp only [dif_pos selected, predicateMerge]
    constructor
    · intro _
      exact selected
    · intro _
      exact ((equalSizeLabelIso (subtypeListing listing P) (subtypeListing listing Q)
        ((selection_size_listing listing P).trans
          (same.trans (selection_size_listing listing Q).symm))).forward ⟨v, selected⟩).property
  · simp only [dif_neg selected, predicateMerge]
    have complementSame : (subtypeListing listing (fun v => ¬ P v)).elements.length =
        (subtypeListing listing (fun v => ¬ Q v)).elements.length := by
      have leftCount := subset_and_complement_size listing P
      have rightCount := subset_and_complement_size listing Q
      have leftSize := selection_size_listing listing P
      have rightSize := selection_size_listing listing Q
      omega
    constructor
    · intro impossible
      exact False.elim (((equalSizeLabelIso
        (subtypeListing listing (fun v => ¬ P v))
        (subtypeListing listing (fun v => ¬ Q v)) complementSame).forward ⟨v, selected⟩).property impossible)
    · intro impossible
      exact False.elim (selected impossible)

end ReducibleFlow.Formal

