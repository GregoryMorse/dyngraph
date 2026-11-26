module
public import SelfcoreChainLabelFrames

@[expose] public section

/-! BOTH independent physical chain-frame/code inverse maps. Ordinary
label tags and designated entries retain root, mark position and fatness. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

theorem selfcore_chain_label_frame_ext {h m : V} {depth : Nat} {markEntry : Bool}
    (first second : SelfcoreChainLabelFrame h m depth markEntry)
    (owner : first.owner = second.owner) (entry : first.entry = second.entry) : first = second := by
  cases first
  cases second
  cases owner
  cases entry
  rfl

theorem selfcore_chain_label_code_ext {h m : V} {depth : Nat} {markEntry : Bool}
    (first second : SelfcoreChainLabelCode h m depth markEntry)
    (tags : first.tag = second.tag) (choices : ∀ i, (first.choices i).val = (second.choices i).val) : first = second := by
  cases first with
  | mk firstTag firstChoices firstFat =>
    cases second with
    | mk secondTag secondChoices secondFat =>
      dsimp only at tags choices
      cases tags
      have same : firstChoices = secondChoices := funext (fun i => Subtype.ext (choices i))
      cases same
      rfl

theorem selfcore_chain_label_frame_roundtrip {h m : V} (different : m ≠ h) {depth : Nat} {markEntry : Bool}
    (frame : SelfcoreChainLabelFrame h m depth markEntry) :
    selfcoreChainCodeToFrame different (selfcoreChainFrameToCode frame) = frame := by
  classical
  apply selfcore_chain_label_frame_ext
  · funext v
    change selfcoreChainOwner (fun a => frame.owner a.val) v = frame.owner v
    by_cases root : v = h
    · subst v
      simp only [selfcoreChainOwner, dite_true]
      exact frame.root.symm
    · by_cases mark : v = m
      · subst v
        simp only [selfcoreChainOwner, dite_eq_right root, dite_true]
        exact frame.mark.symm
      · simp only [selfcoreChainOwner, dite_eq_right root, dite_eq_right mark]
  · funext i
    cases i using Fin.cases with
    | zero => exact frame.rootEntry.symm
    | succ i =>
      by_cases same : frame.entry i.succ = m
      · simp only [selfcoreChainCodeToFrame, selfcoreChainFrameToCode, Fin.cases_succ, dite_eq_left same]
        exact same.symm
      · simp only [selfcoreChainCodeToFrame, selfcoreChainFrameToCode, Fin.cases_succ, dite_eq_right same]

theorem selfcore_chain_label_code_roundtrip {h m : V} (different : m ≠ h) {depth : Nat} {markEntry : Bool}
    (code : SelfcoreChainLabelCode h m depth markEntry) :
    selfcoreChainFrameToCode (selfcoreChainCodeToFrame different code) = code := by
  classical
  apply selfcore_chain_label_code_ext
  · funext a
    change selfcoreChainOwner code.tag a.val = code.tag a
    simp only [selfcoreChainOwner, dite_eq_right a.property.1, dite_eq_right a.property.2]
  · intro i
    cases choice : (code.choices i).val with
    | none => simp [selfcoreChainFrameToCode, selfcoreChainCodeToFrame, choice]
    | some a =>
      simp only [selfcoreChainFrameToCode, selfcoreChainCodeToFrame, Fin.cases_succ, choice, dite_eq_right a.property.2]

noncomputable def selfcoreChainLabelIso {h m : V} (different : m ≠ h) (depth : Nat) (markEntry : Bool) :
    LabelIso (SelfcoreChainLabelFrame h m depth markEntry) (SelfcoreChainLabelCode h m depth markEntry) where
  forward := selfcoreChainFrameToCode
  backward := selfcoreChainCodeToFrame different
  left_inverse := selfcore_chain_label_frame_roundtrip different
  right_inverse := selfcore_chain_label_code_roundtrip different

end ReducibleFlow.Formal

