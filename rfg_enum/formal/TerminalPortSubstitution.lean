module
public import TerminalFlatCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {B : Type u} {C : Type w}

def terminalPortBlock : Sum B C → Prop
  | .inl _ => True
  | .inr _ => False

def terminalPortLabel : Sum B C → Option C
  | .inl _ => none
  | .inr v => some v

/-- Replace the block atom of an outer graph by a prescribed inner
graph. All entering edges use the entry and all exiting edges use the
selected exit. This is a constructor, not a supplied SCC certificate. -/
def terminalPortRelation (I : B → B → Prop) (F : Option C → Option C → Prop)
    (entry exit : B) : Sum B C → Sum B C → Prop
  | .inl p, .inl q => I p q
  | .inl p, .inr q => p = exit ∧ F none (some q)
  | .inr p, .inl q => q = entry ∧ F (some p) none
  | .inr p, .inr q => F (some p) (some q)

def terminalSourcePort (exit : B) : Option C → Sum B C
  | none => .inl exit
  | some v => .inr v

def terminalTargetPort (entry : B) : Option C → Sum B C
  | none => .inl entry
  | some v => .inr v

theorem terminal_source_port_label (exit : B) (v : Option C) :
    terminalPortLabel (terminalSourcePort exit v) = v := by cases v <;> rfl

theorem terminal_target_port_label (entry : B) (v : Option C) :
    terminalPortLabel (terminalTargetPort entry v) = v := by cases v <;> rfl

theorem terminal_port_edge_labels {I : B → B → Prop} {F : Option C → Option C → Prop}
    {entry exit : B} {p q : Sum B C} (edge : terminalPortRelation I F entry exit p q) :
    terminalPortLabel p = terminalPortLabel q ∨ F (terminalPortLabel p) (terminalPortLabel q) := by
  cases p with
  | inl p =>
      cases q with
      | inl q => exact Or.inl rfl
      | inr q => exact Or.inr edge.2
  | inr p =>
      cases q with
      | inl q => exact Or.inr edge.2
      | inr q => exact Or.inr edge

theorem terminal_port_external_edge {I : B → B → Prop} {F : Option C → Option C → Prop}
    {entry exit : B} {p q : Option C} (different : p ≠ q) (edge : F p q) :
    terminalPortRelation I F entry exit (terminalSourcePort exit p) (terminalTargetPort entry q) := by
  cases p with
  | none =>
      cases q with
      | none => exact False.elim (different rfl)
      | some q => exact ⟨rfl, edge⟩
  | some p =>
      cases q with
      | none => exact ⟨rfl, edge⟩
      | some q => exact edge

theorem terminal_port_quotient (I : B → B → Prop) (F : Option C → Option C → Prop)
    (entry exit : B) (loopless : Loopless F) :
    quotientRelation (terminalPortRelation I F entry exit) terminalPortLabel = F := by
  funext p q
  apply propext
  constructor
  · intro ⟨different, x, y, source, target, edge⟩
    rcases terminal_port_edge_labels edge with same | old
    · exact False.elim (different (source.symm.trans (same.trans target)))
    · exact source ▸ target ▸ old
  · intro edge
    have different : p ≠ q := fun same => loopless q (same ▸ edge)
    exact ⟨different, terminalSourcePort exit p, terminalTargetPort entry q,
      terminal_source_port_label exit p, terminal_target_port_label entry q,
      terminal_port_external_edge different edge⟩

theorem terminal_port_loopless {I : B → B → Prop} {F : Option C → Option C → Prop}
    (inner : Loopless I) (outer : Loopless F) (entry exit : B) :
    Loopless (terminalPortRelation I F entry exit) := by
  intro v
  cases v with
  | inl v => exact inner v
  | inr v => exact outer (some v)

theorem terminal_port_fibers {I : B → B → Prop} {F : Option C → Option C → Prop}
    (inner : Strong I) (entry exit : B) : StrongFibers (terminalPortRelation I F entry exit) terminalPortLabel := by
  intro p q same
  cases p with
  | inl p =>
      cases q with
      | inl q => exact reach_map Sum.inl (fun _ _ edge => ⟨rfl, rfl, edge⟩) (inner p q)
      | inr q => cases same
  | inr p =>
      cases q with
      | inl q => cases same
      | inr q =>
          have equal : p = q := Option.some.inj same
          subst q
          exact .refl

theorem terminal_port_strong {I : B → B → Prop} {F : Option C → Option C → Prop}
    (inner : Strong I) (outer : Strong F) (loopless : Loopless F) (entry exit : B) :
    Strong (terminalPortRelation I F entry exit) := by
  have quotient := terminal_port_quotient I F entry exit loopless
  exact quotient_strong_fiber_lift (terminal_port_fibers inner entry exit) (quotient.symm ▸ outer)

theorem terminal_port_common_entry {I : B → B → Prop} {F : Option C → Option C → Prop}
    (entry exit : B) : ∀ p q, ¬ terminalPortBlock p → terminalPortBlock q →
      terminalPortRelation I F entry exit p q → q = Sum.inl entry := by
  intro p q outside inside edge
  cases p with
  | inl p => exact False.elim (outside True.intro)
  | inr p =>
      cases q with
      | inl q => exact congrArg Sum.inl edge.1
      | inr q => exact False.elim inside

def terminalInnerLabels : LabelIso B {v : Sum B C // terminalPortBlock v} where
  forward v := ⟨Sum.inl v, True.intro⟩
  backward v := by
    cases v with
    | mk value member =>
        cases value with
        | inl p => exact p
        | inr _ => exact False.elim member
  left_inverse _ := rfl
  right_inverse v := by
    cases v with
    | mk value member =>
        cases value with
        | inl _ => rfl
        | inr _ => exact False.elim member

def terminalOuterLabels : LabelIso C {v : Sum B C // ¬ terminalPortBlock v} where
  forward v := ⟨Sum.inr v, fun impossible => impossible⟩
  backward v := by
    cases v with
    | mk value member =>
        cases value with
        | inl _ => exact False.elim (member True.intro)
        | inr p => exact p
  left_inverse _ := rfl
  right_inverse v := by
    cases v with
    | mk value member =>
        cases value with
        | inl _ => exact False.elim (member True.intro)
        | inr _ => rfl

def terminalInnerGraphIso (I : B → B → Prop) (F : Option C → Option C → Prop) (entry exit : B) :
    GraphIso I (inducedRelation (terminalPortRelation I F entry exit) terminalPortBlock) where
  forward := terminalInnerLabels.forward
  backward := terminalInnerLabels.backward
  left_inverse := terminalInnerLabels.left_inverse
  right_inverse := terminalInnerLabels.right_inverse
  edge_iff _ _ := Iff.rfl

def terminalBlockQuotientLabels : LabelIso (Option {v : Sum B C // ¬ terminalPortBlock v}) (Option C) where
  forward := Option.map terminalOuterLabels.backward
  backward := Option.map terminalOuterLabels.forward
  left_inverse := label_iso_option_roundtrip terminalOuterLabels.symm
  right_inverse := label_iso_option_roundtrip terminalOuterLabels

theorem terminal_block_label_forward (v : Sum B C) :
    terminalBlockQuotientLabels.forward (blockVertex terminalPortBlock v) = terminalPortLabel v := by
  cases v with
  | inl p => rw [block_vertex_none.mpr True.intro]; rfl
  | inr q => rw [block_vertex_some terminalPortBlock ⟨Sum.inr q, fun impossible => impossible⟩]; rfl

def terminalBlockQuotientIso (I : B → B → Prop) (F : Option C → Option C → Prop)
    (entry exit : B) (loopless : Loopless F) :
    GraphIso (blockRelation (terminalPortRelation I F entry exit) terminalPortBlock) F where
  forward := terminalBlockQuotientLabels.forward
  backward := terminalBlockQuotientLabels.backward
  left_inverse := terminalBlockQuotientLabels.left_inverse
  right_inverse := terminalBlockQuotientLabels.right_inverse
  edge_iff := by
    intro p q
    constructor
    · intro ⟨different, x, y, source, target, edge⟩
      have xImage : terminalPortLabel x = terminalBlockQuotientLabels.forward p :=
        (terminal_block_label_forward x).symm.trans (congrArg terminalBlockQuotientLabels.forward source)
      have yImage : terminalPortLabel y = terminalBlockQuotientLabels.forward q :=
        (terminal_block_label_forward y).symm.trans (congrArg terminalBlockQuotientLabels.forward target)
      rcases terminal_port_edge_labels edge with same | old
      · exact False.elim (different (label_iso_injective terminalBlockQuotientLabels
          (xImage.symm.trans (same.trans yImage))))
      · exact xImage ▸ yImage ▸ old
    · intro edge
      have different : p ≠ q := fun same => loopless _ (congrArg terminalBlockQuotientLabels.forward same ▸ edge)
      let x := terminalSourcePort exit (terminalBlockQuotientLabels.forward p)
      let y := terminalTargetPort entry (terminalBlockQuotientLabels.forward q)
      have source : blockVertex terminalPortBlock x = p := label_iso_injective terminalBlockQuotientLabels
        ((terminal_block_label_forward x).trans (terminal_source_port_label exit _))
      have target : blockVertex terminalPortBlock y = q := label_iso_injective terminalBlockQuotientLabels
        ((terminal_block_label_forward y).trans (terminal_target_port_label entry _))
      exact ⟨different, x, y, source, target, terminal_port_external_edge
        (fun same => different (label_iso_injective terminalBlockQuotientLabels same)) edge⟩

end ReducibleFlow.Formal

