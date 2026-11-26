module
public import FinitePermutationWords
public import FiniteRelabelingGroups
public import TerminalFlatCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def rootFixingRestrictedLabels (root : V) (labels : RootFixingLabelIso root) :
    LabelIso {vertex : V // vertex ≠ root} {vertex : V // vertex ≠ root} where
  forward vertex := ⟨labels.val.forward vertex.val, by
    intro same
    have original := congrArg labels.val.backward (same.trans labels.property.symm)
    exact vertex.property (by simpa only [labels.val.left_inverse] using original)⟩
  backward vertex := ⟨labels.val.backward vertex.val, by
    intro same
    have original := congrArg labels.val.forward same
    exact vertex.property (by simpa only [labels.val.right_inverse, labels.property] using original)⟩
  left_inverse vertex := Subtype.ext (labels.val.left_inverse vertex.val)
  right_inverse vertex := Subtype.ext (labels.val.right_inverse vertex.val)

noncomputable def rootFixingExtendedLabels (root : V)
    (labels : LabelIso {vertex : V // vertex ≠ root} {vertex : V // vertex ≠ root}) :
    RootFixingLabelIso root := by
  classical
  let extended : LabelIso V V := {
    forward := fun vertex => if away : vertex = root then root else (labels.forward ⟨vertex, away⟩).val
    backward := fun vertex => if away : vertex = root then root else (labels.backward ⟨vertex, away⟩).val
    left_inverse := by
      intro vertex
      by_cases atRoot : vertex = root
      · subst vertex
        simp
      · have imageAway := (labels.forward ⟨vertex, atRoot⟩).property
        simp only [dif_neg atRoot, dif_neg imageAway]
        exact congrArg Subtype.val (labels.left_inverse ⟨vertex, atRoot⟩)
    right_inverse := by
      intro vertex
      by_cases atRoot : vertex = root
      · subst vertex
        simp
      · have imageAway := (labels.backward ⟨vertex, atRoot⟩).property
        simp only [dif_neg atRoot, dif_neg imageAway]
        exact congrArg Subtype.val (labels.right_inverse ⟨vertex, atRoot⟩) }
  exact ⟨extended, by simp [extended]⟩

noncomputable def rootFixingRestrictionLabels (root : V) :
    LabelIso (RootFixingLabelIso root)
      (LabelIso {vertex : V // vertex ≠ root} {vertex : V // vertex ≠ root}) where
  forward := rootFixingRestrictedLabels root
  backward := rootFixingExtendedLabels root
  left_inverse := by
    classical
    intro labels
    apply Subtype.ext
    apply label_iso_ext
    intro vertex
    change (if atRoot : vertex = root then root else labels.val.forward vertex) = labels.val.forward vertex
    by_cases atRoot : vertex = root
    · subst vertex
      simp [labels.property]
    · simp only [dif_neg atRoot]
  right_inverse := by
    classical
    intro labels
    apply label_iso_ext
    intro vertex
    apply Subtype.ext
    change (if atRoot : vertex.val = root then root else (labels.forward ⟨vertex.val, atRoot⟩).val) =
      (labels.forward vertex).val
    simp only [dif_neg vertex.property]

theorem root_fixing_label_iso_listing_factorial (vertices : FiniteListing V) (root : V) :
    (rootFixingLabelIsoListing vertices root).elements.length = Factorial (vertices.elements.length - 1) := by
  let complement := subtypeListing vertices (fun vertex => vertex ≠ root)
  have counted := bijection_listing_length (rootFixingLabelIsoListing vertices root)
    (labelIsoListing complement) (rootFixingRestrictionLabels root).forward
    (rootFixingRestrictionLabels root).backward (rootFixingRestrictionLabels root).left_inverse
    (rootFixingRestrictionLabels root).right_inverse
  rw [label_iso_listing_factorial, split_root_complement_size] at counted
  exact counted

end ReducibleFlow.Formal

