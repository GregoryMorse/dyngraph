module
public import TerminalFlatMass

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- The two exits are distinct actual labels. Their weighted sum is
the entry capacity plus its unique predecessor's capacity. -/
theorem allowed_terminal_exit_weight_sum (vertices : FiniteListing V) (weight : V → Nat)
    {I : V → V → Prop} {entry p : V} (loopless : Loopless I) (edge : I p entry)
    (only : ∀ v, I v entry → v = p) :
    ((allowedTerminalExitListing vertices I entry).elements.map (fun v => weight v.val)).sum =
      weight entry + weight p := by
  classical
  have different : p ≠ entry := fun same => loopless entry (same ▸ edge)
  let labels : LabelIso (AllowedTerminalExit I entry) Bool := {
    forward := fun v => if v.val = entry then false else true
    backward := fun bit => match bit with
      | false => ⟨entry, Or.inl rfl⟩
      | true => ⟨p, Or.inr edge⟩
    left_inverse := by
      intro v
      by_cases same : v.val = entry
      · simp only [if_pos same]
        exact Subtype.ext same.symm
      · simp only [if_neg same]
        exact Subtype.ext (only v.val (v.property.resolve_left same)).symm
    right_inverse := by
      intro bit
      cases bit
      · simp
      · simp [different]
  }
  let targetWeight : Bool → Nat := fun bit => match bit with
    | false => weight entry
    | true => weight p
  have transported := weighted_sum_relabel (allowedTerminalExitListing vertices I entry) boolListing labels
    (fun v => weight v.val) targetWeight (by
      intro v
      by_cases same : v.val = entry
      · change weight v.val = targetWeight (if v.val = entry then false else true)
        rw [if_pos same]
        exact congrArg weight same
      · change weight v.val = targetWeight (if v.val = entry then false else true)
        rw [if_neg same]
        exact congrArg weight (only v.val (v.property.resolve_left same)))
  exact transported.trans (by simp only [boolListing, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, targetWeight, Nat.add_zero])

theorem two_root_terminal_exit_weight_sum (vertices : FiniteListing V) (weight : V → Nat)
    {I : V → V → Prop} {entry b : V} (terminal : TwoRootTerminal I entry b) :
    ∃ p, I p entry ∧
      ((allowedTerminalExitListing vertices I entry).elements.map (fun v => weight v.val)).sum =
        weight entry + weight p := by
  obtain ⟨p, edge, only⟩ := (two_root_terminal_mark_predecessors vertices terminal).1
  exact ⟨p, edge, allowed_terminal_exit_weight_sum vertices weight terminal.loopless edge only⟩

end ReducibleFlow.Formal

