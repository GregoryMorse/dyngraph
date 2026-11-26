module
public import FiniteLabelIsoListing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def labelIsoPointAction (V : Type u) : FiniteGroupAction (LabelIso V V) V where
  one := LabelIso.identity V
  multiply first second := second.trans first
  inverse := LabelIso.symm
  one_multiply := fun _ => label_iso_ext (fun _ => rfl)
  multiply_one := fun _ => label_iso_ext (fun _ => rfl)
  multiply_assoc := fun _ _ _ => label_iso_ext (fun _ => rfl)
  inverse_multiply := fun labels => label_iso_ext labels.left_inverse
  multiply_inverse := fun labels => label_iso_ext labels.right_inverse
  act := LabelIso.forward
  one_act := fun _ => rfl
  multiply_act := fun _ _ _ => rfl

def rootFixingLabelIsoPointAction (root : V) : FiniteGroupAction (RootFixingLabelIso root) V where
  one := ⟨LabelIso.identity V, rfl⟩
  multiply first second := ⟨second.val.trans first.val,
    (congrArg first.val.forward second.property).trans first.property⟩
  inverse labels := ⟨labels.val.symm, label_iso_backward_root labels.val labels.property⟩
  one_multiply := fun _ => Subtype.ext (label_iso_ext (fun _ => rfl))
  multiply_one := fun _ => Subtype.ext (label_iso_ext (fun _ => rfl))
  multiply_assoc := fun _ _ _ => Subtype.ext (label_iso_ext (fun _ => rfl))
  inverse_multiply := fun labels => Subtype.ext (label_iso_ext labels.val.left_inverse)
  multiply_inverse := fun labels => Subtype.ext (label_iso_ext labels.val.right_inverse)
  act labels := labels.val.forward
  one_act := fun _ => rfl
  multiply_act := fun _ _ _ => rfl

theorem root_fixing_label_action_fixes_root (root : V) (labels : RootFixingLabelIso root) :
    (rootFixingLabelIsoPointAction root).act labels root = root := labels.property

theorem root_fixing_label_action_inverse_fixes_root (root : V) (labels : RootFixingLabelIso root) :
    (rootFixingLabelIsoPointAction root).act ((rootFixingLabelIsoPointAction root).inverse labels) root = root :=
  label_iso_backward_root labels.val labels.property

end ReducibleFlow.Formal


