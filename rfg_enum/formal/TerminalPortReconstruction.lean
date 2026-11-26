module
public import TerminalPortRecovery

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {B : Type u} {C : Type w}

def terminalPortInner (E : Sum B C → Sum B C → Prop) (p q : B) : Prop := E (Sum.inl p) (Sum.inl q)

def terminalPortOuter (E : Sum B C → Sum B C → Prop) : Option C → Option C → Prop :=
  quotientRelation E terminalPortLabel

theorem terminal_port_label_none {v : Sum B C} :
    terminalPortLabel v = none ↔ terminalPortBlock v := by
  cases v <;> simp [terminalPortLabel, terminalPortBlock]

theorem terminal_port_label_some {v : Sum B C} {c : C} :
    terminalPortLabel v = some c ↔ v = Sum.inr c := terminal_port_label_root

theorem terminal_port_quotient_external {E : Sum B C → Sum B C → Prop} {p q : Sum B C}
    (different : terminalPortLabel p ≠ terminalPortLabel q) (edge : E p q) :
    terminalPortOuter E (terminalPortLabel p) (terminalPortLabel q) := ⟨different, p, q, rfl, rfl, edge⟩

theorem terminal_port_outer_left_right {E : Sum B C → Sum B C → Prop} {exit : B}
    (onlyExit : ∀ p q, E (Sum.inl p) (Sum.inr q) → p = exit) (q : C) :
    terminalPortOuter E none (some q) ↔ E (Sum.inl exit) (Sum.inr q) := by
  constructor
  · intro ⟨_, x, y, source, target, edge⟩
    have atTarget : y = Sum.inr q := terminal_port_label_some.mp target
    subst y
    cases x with
    | inl p => exact onlyExit p q edge ▸ edge
    | inr p => cases source
  · intro edge
    exact terminal_port_quotient_external (by simp [terminalPortLabel]) edge

theorem terminal_port_outer_right_left {E : Sum B C → Sum B C → Prop} {entry : B}
    (onlyEntry : ∀ p q, E (Sum.inr p) (Sum.inl q) → q = entry) (p : C) :
    terminalPortOuter E (some p) none ↔ E (Sum.inr p) (Sum.inl entry) := by
  constructor
  · intro ⟨_, x, y, source, target, edge⟩
    have atSource : x = Sum.inr p := terminal_port_label_some.mp source
    subst x
    cases y with
    | inl q => exact onlyEntry p q edge ▸ edge
    | inr q => cases target
  · intro edge
    exact terminal_port_quotient_external (by simp [terminalPortLabel]) edge

theorem terminal_port_outer_right_right {E : Sum B C → Sum B C → Prop}
    (loopless : Loopless E) (p q : C) :
    terminalPortOuter E (some p) (some q) ↔ E (Sum.inr p) (Sum.inr q) := by
  constructor
  · intro ⟨_, x, y, source, target, edge⟩
    exact terminal_port_label_some.mp source ▸ terminal_port_label_some.mp target ▸ edge
  · intro edge
    exact terminal_port_quotient_external (p := Sum.inr p) (q := Sum.inr q) (fun same =>
      loopless (Sum.inr q) (congrArg Sum.inr (Option.some.inj same) ▸ edge)) edge

/-- Reconstruction uses only the actual graph, its unique ports and
the exact quotient. There is no choice of a shadow edge set. -/
theorem terminal_port_reconstruction (E : Sum B C → Sum B C → Prop) (entry exit : B)
    (loopless : Loopless E)
    (onlyEntry : ∀ p q, E (Sum.inr p) (Sum.inl q) → q = entry)
    (onlyExit : ∀ p q, E (Sum.inl p) (Sum.inr q) → p = exit) :
    terminalPortRelation (terminalPortInner E) (terminalPortOuter E) entry exit = E := by
  funext p q
  apply propext
  cases p with
  | inl p =>
      cases q with
      | inl q => exact Iff.rfl
      | inr q =>
          constructor
          · intro ⟨same, edge⟩
            exact same.symm ▸ (terminal_port_outer_left_right onlyExit q).mp edge
          · intro edge
            exact ⟨onlyExit p q edge, (terminal_port_outer_left_right onlyExit q).mpr
              (onlyExit p q edge ▸ edge)⟩
  | inr p =>
      cases q with
      | inl q =>
          constructor
          · intro ⟨same, edge⟩
            exact same.symm ▸ (terminal_port_outer_right_left onlyEntry p).mp edge
          · intro edge
            exact ⟨onlyEntry p q edge, (terminal_port_outer_right_left onlyEntry p).mpr
              (onlyEntry p q edge ▸ edge)⟩
      | inr q => exact terminal_port_outer_right_right loopless p q

theorem terminal_port_inner_roundtrip (I : B → B → Prop) (F : Option C → Option C → Prop)
    (entry exit : B) : terminalPortInner (terminalPortRelation I F entry exit) = I := rfl

theorem terminal_port_outer_roundtrip (I : B → B → Prop) (F : Option C → Option C → Prop)
    (entry exit : B) (loopless : Loopless F) :
    terminalPortOuter (terminalPortRelation I F entry exit) = F := terminal_port_quotient I F entry exit loopless

end ReducibleFlow.Formal

