module
public import TerminalPortCompleteness

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev AllowedTerminalExit (I : V → V → Prop) (entry : V) := {v : V // v = entry ∨ I v entry}

noncomputable def allowedTerminalExitListing (vertices : FiniteListing V) (I : V → V → Prop) (entry : V) :
    FiniteListing (AllowedTerminalExit I entry) := subtypeListing vertices _

theorem allowed_terminal_exits_exact (vertices : FiniteListing V) {I : V → V → Prop} {entry b : V}
    (terminal : TwoRootTerminal I entry b) :
    ∃ p, I p entry ∧ p ≠ entry ∧ ∀ v, (v = entry ∨ I v entry) ↔ v = entry ∨ v = p := by
  obtain ⟨p, edge, only⟩ := (two_root_terminal_mark_predecessors vertices terminal).1
  refine ⟨p, edge, fun same => terminal.loopless entry (same ▸ edge), ?_⟩
  intro v
  constructor
  · intro allowed
    exact allowed.imp_right (only v)
  · intro allowed
    exact allowed.imp_right (fun (same : v = p) => same.symm ▸ edge)

/-- These are two actual, distinct exit vertices, also for the
smallest two-vertex inner terminal. -/
theorem allowed_terminal_exit_count (vertices : FiniteListing V) {I : V → V → Prop} {entry b : V}
    (terminal : TwoRootTerminal I entry b) :
    finiteCardinality ⟨allowedTerminalExitListing vertices I entry⟩ = 2 := by
  obtain ⟨p, edge, different, only⟩ := allowed_terminal_exits_exact vertices terminal
  have two : ExactlyTwoPredecessors (fun v (_ : V) => v = entry ∨ I v entry) entry :=
    ⟨entry, p, Or.inl rfl, Or.inr edge, Ne.symm different,
      fun v allowed => (only v).mp allowed⟩
  exact exactly_two_predecessor_count vertices two

end ReducibleFlow.Formal

