module
public import ColoredLabelIsomorphisms
public import FlatStrongCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

/-- Equal-size subsets of the same finite labels are carried to each
other by a permutation, including their unselected complements. -/
noncomputable def equalSizeSubsetLabels (vertices : FiniteListing V) (first second : V → Prop)
    (same : selectionSize vertices.elements first = selectionSize vertices.elements second) :
    {labels : LabelIso V V // ∀ v, second (labels.forward v) ↔ first v} := by
  let colors := equalColorSizeLabels vertices vertices
    (fun v => decide (first v)) (fun v => decide (second v)) (by
      intro bit
      change (subtypeListing vertices (fun v => decide (first v) = bit)).elements.length =
        (subtypeListing vertices (fun v => decide (second v) = bit)).elements.length
      rw [selection_size_listing, selection_size_listing]
      cases bit with
      | true => simpa only [decide_eq_true_eq] using same
      | false =>
        simp only [decide_eq_false_iff_not]
        have firstSplit := selection_size_complement vertices.elements first
        have secondSplit := selection_size_complement vertices.elements second
        omega)
  refine ⟨colors.val, ?_⟩
  intro v
  have marked := Bool.eq_iff_iff.mp (colors.property v)
  simpa only [decide_eq_true_eq] using marked

/-- A permutation of a subset extends by the identity on all other
labels, rather than relabeling irrelevant old sources. -/
noncomputable def extendSubtypePermutation (allowed : V → Prop)
    (labels : LabelIso {v : V // allowed v} {v : V // allowed v}) : LabelIso V V where
  forward v := if inside : allowed v then (labels.forward ⟨v, inside⟩).val else v
  backward v := if inside : allowed v then (labels.backward ⟨v, inside⟩).val else v
  left_inverse := by
    intro v
    by_cases inside : allowed v
    · rw [dif_pos inside, dif_pos (labels.forward ⟨v, inside⟩).property]
      exact congrArg Subtype.val (labels.left_inverse ⟨v, inside⟩)
    · rw [dif_neg inside, dif_neg inside]
  right_inverse := by
    intro v
    by_cases inside : allowed v
    · rw [dif_pos inside, dif_pos (labels.backward ⟨v, inside⟩).property]
      exact congrArg Subtype.val (labels.right_inverse ⟨v, inside⟩)
    · rw [dif_neg inside, dif_neg inside]

theorem extend_subtype_permutation_inside (allowed : V → Prop)
    (labels : LabelIso {v : V // allowed v} {v : V // allowed v}) (v : V) (inside : allowed v) :
    (extendSubtypePermutation allowed labels).forward v = (labels.forward ⟨v, inside⟩).val := by
  change (if h : allowed v then (labels.forward ⟨v, h⟩).val else v) = _
  rw [dif_pos inside]

theorem extend_subtype_permutation_outside (allowed : V → Prop)
    (labels : LabelIso {v : V // allowed v} {v : V // allowed v}) (v : V) (outside : ¬ allowed v) :
    (extendSubtypePermutation allowed labels).forward v = v := by
  change (if h : allowed v then (labels.forward ⟨v, h⟩).val else v) = _
  rw [dif_neg outside]

theorem extend_subtype_permutation_membership (allowed : V → Prop)
    (labels : LabelIso {v : V // allowed v} {v : V // allowed v}) (v : V) :
    allowed ((extendSubtypePermutation allowed labels).forward v) ↔ allowed v := by
  by_cases inside : allowed v
  · rw [extend_subtype_permutation_inside allowed labels v inside]
    exact ⟨fun _ => inside, fun _ => (labels.forward ⟨v, inside⟩).property⟩
  · rw [extend_subtype_permutation_outside allowed labels v inside]

end ReducibleFlow.Formal

