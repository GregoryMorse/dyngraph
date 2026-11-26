module
public import FixedRootPermutationRestriction

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev RootExitFixingLabelIso (root exit : V) :=
  {labels : LabelIso V V // labels.forward root = root ∧ labels.forward exit = exit}

noncomputable def rootExitFixingLabelIsoListing (vertices : FiniteListing V) (root exit : V) :
    FiniteListing (RootExitFixingLabelIso root exit) :=
  subtypeListing (labelIsoListing vertices) (fun labels => labels.forward root = root ∧ labels.forward exit = exit)

def rootExitFixingLabelIsoPointAction (root exit : V) :
    FiniteGroupAction (RootExitFixingLabelIso root exit) V where
  one := ⟨LabelIso.identity V, ⟨rfl, rfl⟩⟩
  multiply first second := ⟨second.val.trans first.val,
    ⟨(congrArg first.val.forward second.property.1).trans first.property.1,
      (congrArg first.val.forward second.property.2).trans first.property.2⟩⟩
  inverse labels := ⟨labels.val.symm,
    ⟨label_iso_backward_root labels.val labels.property.1,
      label_iso_backward_root labels.val labels.property.2⟩⟩
  one_multiply := fun _ => Subtype.ext (label_iso_ext (fun _ => rfl))
  multiply_one := fun _ => Subtype.ext (label_iso_ext (fun _ => rfl))
  multiply_assoc := fun _ _ _ => Subtype.ext (label_iso_ext (fun _ => rfl))
  inverse_multiply := fun labels => Subtype.ext (label_iso_ext labels.val.left_inverse)
  multiply_inverse := fun labels => Subtype.ext (label_iso_ext labels.val.right_inverse)
  act labels := labels.val.forward
  one_act := fun _ => rfl
  multiply_act := fun _ _ _ => rfl

theorem root_exit_label_action_fixes_root (root exit : V) (labels : RootExitFixingLabelIso root exit) :
    (rootExitFixingLabelIsoPointAction root exit).act labels root = root := labels.property.1

theorem root_exit_label_action_fixes_exit (root exit : V) (labels : RootExitFixingLabelIso root exit) :
    (rootExitFixingLabelIsoPointAction root exit).act labels exit = exit := labels.property.2

noncomputable def rootExitComplementLabels (root exit : V) (away : exit ≠ root) :
    LabelIso (RootExitFixingLabelIso root exit)
      (RootFixingLabelIso (⟨exit, away⟩ : {vertex : V // vertex ≠ root})) where
  forward labels := ⟨rootFixingRestrictedLabels root ⟨labels.val, labels.property.1⟩,
    Subtype.ext labels.property.2⟩
  backward labels := by
    classical
    let extended := rootFixingExtendedLabels root labels.val
    refine ⟨extended.val, extended.property, ?_⟩
    change (if atRoot : exit = root then root else (labels.val.forward ⟨exit, atRoot⟩).val) = exit
    simp only [dif_neg away]
    exact congrArg Subtype.val labels.property
  left_inverse := by
    intro labels
    apply Subtype.ext
    exact congrArg (fun fixed : RootFixingLabelIso root => fixed.val)
      ((rootFixingRestrictionLabels root).left_inverse ⟨labels.val, labels.property.1⟩)
  right_inverse := by
    intro labels
    apply Subtype.ext
    exact (rootFixingRestrictionLabels root).right_inverse labels.val

theorem root_exit_fixing_label_iso_listing_factorial (vertices : FiniteListing V)
    (root exit : V) (away : exit ≠ root) :
    (rootExitFixingLabelIsoListing vertices root exit).elements.length =
      Factorial (vertices.elements.length - 2) := by
  let complement := subtypeListing vertices (fun vertex => vertex ≠ root)
  have counted := bijection_listing_length (rootExitFixingLabelIsoListing vertices root exit)
    (rootFixingLabelIsoListing complement ⟨exit, away⟩)
    (rootExitComplementLabels root exit away).forward (rootExitComplementLabels root exit away).backward
    (rootExitComplementLabels root exit away).left_inverse (rootExitComplementLabels root exit away).right_inverse
  rw [root_fixing_label_iso_listing_factorial, split_root_complement_size] at counted
  simpa only [Nat.sub_sub] using counted

end ReducibleFlow.Formal

