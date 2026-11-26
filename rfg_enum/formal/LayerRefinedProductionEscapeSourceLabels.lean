module
public import LayerRefinedProductionTaggedEscapes

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

open Classical

noncomputable def layerRefinedProductionEscapeChoiceBits :
    (degree total : Nat) → LayerRefinedProductionEscapeChoice degree total → Fin total → Bool
  | 0, _, _, _ => true
  | _ + 1, _, chosen, source => decide (chosen source)

noncomputable def layerRefinedProductionEscapeChoiceFromBits :
    (degree total : Nat) → (Fin total → Bool) → LayerRefinedProductionEscapeChoice degree total
  | 0, _, _ => PUnit.unit
  | _ + 1, _, bits => fun source => bits source = true

theorem layer_refined_production_escape_choice_bits_forced (degree total : Nat)
    (choice : LayerRefinedProductionEscapeChoice degree total) (source : Fin total) (zero : degree = 0) :
    layerRefinedProductionEscapeChoiceBits degree total choice source = true := by
  subst degree
  rfl

theorem layer_refined_production_escape_choice_bits_inverse (degree total : Nat)
    (bits : Fin total → Bool) (forced : ∀ source, degree = 0 → bits source = true) (source : Fin total) :
    layerRefinedProductionEscapeChoiceBits degree total
      (layerRefinedProductionEscapeChoiceFromBits degree total bits) source = bits source := by
  cases degree with
  | zero => exact (forced source rfl).symm
  | succ degree =>
    cases bit : bits source <;>
      simp [layerRefinedProductionEscapeChoiceBits, layerRefinedProductionEscapeChoiceFromBits, bit]

theorem layer_refined_production_escape_choice_from_bits_inverse (degree total : Nat)
    (choice : LayerRefinedProductionEscapeChoice degree total) :
    layerRefinedProductionEscapeChoiceFromBits degree total
      (layerRefinedProductionEscapeChoiceBits degree total choice) = choice := by
  cases degree with
  | zero => cases choice; rfl
  | succ degree =>
    funext source
    apply propext
    simp [layerRefinedProductionEscapeChoiceBits, layerRefinedProductionEscapeChoiceFromBits]

/-- Reconstitute the exit bit of every disjoint class-source label.
The degree-zero condition is built into the construction. -/
noncomputable def layerRefinedProductionEscapeAssignmentBits :
    (classes : LayerRefinedProductionClasses) → LayerRefinedProductionEscapeAssignments classes →
      LayerRefinedProductionTaggedEscape (layerRefinedProductionClassSourceTag classes)
  | [], _ => ⟨(fun source => nomatch source), (fun source => nomatch source)⟩
  | head :: tail, choices =>
      ⟨Sum.elim (layerRefinedProductionEscapeChoiceBits head.fst.fst head.snd choices.fst)
        (layerRefinedProductionEscapeAssignmentBits tail choices.snd).val, by
          intro source zero
          cases source with
          | inl source =>
              exact layer_refined_production_escape_choice_bits_forced
                head.fst.fst head.snd choices.fst source zero
          | inr source => exact (layerRefinedProductionEscapeAssignmentBits tail choices.snd).property source zero⟩

noncomputable def layerRefinedProductionEscapeAssignmentFromBits :
    (classes : LayerRefinedProductionClasses) →
      LayerRefinedProductionTaggedEscape (layerRefinedProductionClassSourceTag classes) →
        LayerRefinedProductionEscapeAssignments classes
  | [], _ => PUnit.unit
  | head :: tail, escape =>
      (layerRefinedProductionEscapeChoiceFromBits head.fst.fst head.snd (fun source => escape.val (.inl source)),
        layerRefinedProductionEscapeAssignmentFromBits tail
          ⟨fun source => escape.val (.inr source), fun source zero => escape.property (.inr source) zero⟩)

theorem layer_refined_production_escape_assignment_from_bits_inverse
    (classes : LayerRefinedProductionClasses) (choices : LayerRefinedProductionEscapeAssignments classes) :
    layerRefinedProductionEscapeAssignmentFromBits classes
      (layerRefinedProductionEscapeAssignmentBits classes choices) = choices := by
  induction classes with
  | nil => cases choices; rfl
  | cons head tail ih =>
    apply Prod.ext
    · exact layer_refined_production_escape_choice_from_bits_inverse head.fst.fst head.snd choices.fst
    · exact ih choices.snd

theorem layer_refined_production_escape_assignment_bits_inverse
    (classes : LayerRefinedProductionClasses)
    (escape : LayerRefinedProductionTaggedEscape (layerRefinedProductionClassSourceTag classes)) :
    layerRefinedProductionEscapeAssignmentBits classes
      (layerRefinedProductionEscapeAssignmentFromBits classes escape) = escape := by
  induction classes with
  | nil =>
    apply Subtype.ext
    funext source
    nomatch source
  | cons head tail ih =>
    apply Subtype.ext
    funext source
    cases source with
    | inl source =>
      exact layer_refined_production_escape_choice_bits_inverse head.fst.fst head.snd
        (fun source => escape.val (.inl source))
        (fun source zero => escape.property (.inl source) zero) source
    | inr source =>
      let rest : LayerRefinedProductionTaggedEscape (layerRefinedProductionClassSourceTag tail) :=
        ⟨fun source => escape.val (.inr source), fun source zero => escape.property (.inr source) zero⟩
      have same := congrArg Subtype.val (ih rest)
      exact congrFun same source

noncomputable def layerRefinedProductionEscapeAssignmentLabels (classes : LayerRefinedProductionClasses) :
    LabelIso (LayerRefinedProductionEscapeAssignments classes)
      (LayerRefinedProductionTaggedEscape (layerRefinedProductionClassSourceTag classes)) where
  forward := layerRefinedProductionEscapeAssignmentBits classes
  backward := layerRefinedProductionEscapeAssignmentFromBits classes
  left_inverse := layer_refined_production_escape_assignment_from_bits_inverse classes
  right_inverse := layer_refined_production_escape_assignment_bits_inverse classes

theorem layer_refined_production_escape_choice_bits_histogram (degree total : Nat) (shot : Bool)
    (choice : LayerRefinedProductionEscapeChoice degree total) (output : Nat × Bool) :
    selectionSize (finListing total).elements (fun source =>
      (degree + bitValue (layerRefinedProductionEscapeChoiceBits degree total choice source), shot) = output) =
      layerRefinedProductionEscapeChoiceHistogram degree total shot choice output := by
  cases degree with
  | zero => rfl
  | succ degree =>
    have tests : (fun source : Fin total =>
        (degree + 1 + bitValue (layerRefinedProductionEscapeChoiceBits (degree + 1) total choice source), shot) = output) =
        (fun source => (if choice source then (degree + 1 + 1, shot) else (degree + 1, shot)) = output) := by
      funext source
      apply propext
      by_cases picked : choice source <;>
        simp [layerRefinedProductionEscapeChoiceBits, bitValue, picked]
    rw [tests]
    rfl

/-- The reconstituted per-source escape histogram is exactly the
class-family observation already counted by the numerical dictionary. -/
theorem layer_refined_production_escape_assignment_source_histogram
    (classes : LayerRefinedProductionClasses) (choices : LayerRefinedProductionEscapeAssignments classes) :
    layerRefinedProductionTaggedEscapeHistogram (layerRefinedProductionClassSourceListing classes)
      (layerRefinedProductionClassSourceTag classes)
      (layerRefinedProductionEscapeAssignmentBits classes choices) =
        layerRefinedProductionEscapeAssignmentHistogram classes choices := by
  induction classes with
  | nil => rfl
  | cons head tail ih =>
    funext output
    have tests : (fun source : LayerRefinedProductionClassSource (head :: tail) =>
        layerRefinedProductionTaggedEscapeKey (layerRefinedProductionClassSourceTag (head :: tail))
          (layerRefinedProductionEscapeAssignmentBits (head :: tail) choices) source = output) =
        Sum.elim (fun source =>
          (head.fst.fst + bitValue (layerRefinedProductionEscapeChoiceBits
            head.fst.fst head.snd choices.fst source), head.fst.snd) = output)
          (fun source => layerRefinedProductionTaggedEscapeKey (layerRefinedProductionClassSourceTag tail)
            (layerRefinedProductionEscapeAssignmentBits tail choices.snd) source = output) := by
      funext source
      cases source <;> rfl
    rw [layerRefinedProductionTaggedEscapeHistogram, layerRefinedProductionClassSourceListing, tests,
      selection_size_marked_sum, layer_refined_production_escape_choice_bits_histogram]
    have tailSame := congrFun (ih choices.snd) output
    change _ + layerRefinedProductionTaggedEscapeHistogram (layerRefinedProductionClassSourceListing tail)
      (layerRefinedProductionClassSourceTag tail)
      (layerRefinedProductionEscapeAssignmentBits tail choices.snd) output = _
    rw [tailSame]
    rfl

theorem layer_refined_production_escape_source_literal_sum
    (classes : LayerRefinedProductionClasses) (observe : ((Nat × Bool) → Nat) → Int) :
    ((layerRefinedProductionTaggedEscapeListing (layerRefinedProductionClassSourceListing classes)
      (layerRefinedProductionClassSourceTag classes)).elements.map (fun escape =>
        observe (layerRefinedProductionTaggedEscapeHistogram (layerRefinedProductionClassSourceListing classes)
          (layerRefinedProductionClassSourceTag classes) escape))).sum =
    ((layerRefinedProductionEscapeAssignmentsListing classes).elements.map (fun choices =>
      observe (layerRefinedProductionEscapeAssignmentHistogram classes choices))).sum := by
  exact (weighted_sum_relabel_integer (layerRefinedProductionEscapeAssignmentsListing classes)
    (layerRefinedProductionTaggedEscapeListing (layerRefinedProductionClassSourceListing classes)
      (layerRefinedProductionClassSourceTag classes))
    (layerRefinedProductionEscapeAssignmentLabels classes) _ _ (fun choices => congrArg observe
      (layer_refined_production_escape_assignment_source_histogram classes choices).symm)).symm

end ReducibleFlow.Formal

