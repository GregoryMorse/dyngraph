module
public import TerminalPortSubstitution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {B : Type u} {C : Type w} {V : Type u} {W : Type w}

theorem graph_iso_every_header (target : FiniteListing W) {E : V → V → Prop}
    {F : W → W → Prop} (iso : GraphIso E F) (strong : Strong E)
    (everywhere : ∀ root, T1T2Collapse E root) : ∀ root, T1T2Collapse F root := by
  have targetStrong := graph_iso_strong iso strong
  intro root
  apply (finite_collapse_iff_hu target.elements target.complete (targetStrong root)).mpr
  have valid := iso_hu iso (collapse_hu (everywhere (iso.backward root)))
  simpa only [iso.right_inverse] using valid

theorem terminal_outer_has_exit {F : Option C → Option C → Prop} (strong : Strong F)
    (loopless : Loopless F) (a : C) : ∃ q, F none (some q) := by
  obtain ⟨xs, walk⟩ := reach_has_walk (strong none (some a))
  cases walk with
  | @cons _ next _ _ edge _ =>
      cases next with
      | none => exact False.elim (loopless none edge)
      | some q => exact ⟨q, edge⟩

theorem terminal_port_exit_iff {I : B → B → Prop} {F : Option C → Option C → Prop}
    (entry exit : B) (outgoing : ∃ q, F none (some q)) (v : B) :
    (∃ w, ¬ terminalPortBlock w ∧ terminalPortRelation I F entry exit (Sum.inl v) w) ↔ v = exit := by
  constructor
  · intro ⟨w, outside, edge⟩
    cases w with
    | inl w => exact False.elim (outside True.intro)
    | inr w => exact edge.1
  · intro same
    obtain ⟨q, edge⟩ := outgoing
    exact ⟨Sum.inr q, fun impossible => impossible, same, edge⟩

def terminalReturnGraphIso (I : B → B → Prop) (F : Option C → Option C → Prop)
    (entry exit : B) (outgoing : ∃ q, F none (some q)) :
    GraphIso (entryReturnRelation I entry (fun v => v = exit))
      (returnRelation (terminalPortRelation I F entry exit) terminalPortBlock ⟨Sum.inl entry, True.intro⟩) where
  forward := Option.map terminalInnerLabels.forward
  backward := Option.map terminalInnerLabels.backward
  left_inverse := label_iso_option_roundtrip terminalInnerLabels
  right_inverse := label_iso_option_roundtrip terminalInnerLabels.symm
  edge_iff := by
    intro p q
    cases p with
    | none =>
        cases q with
        | none => exact Iff.rfl
        | some q => exact ⟨fun same => congrArg terminalInnerLabels.forward same,
            fun same => label_iso_injective terminalInnerLabels same⟩
    | some p =>
        cases q with
        | none => exact (terminal_port_exit_iff entry exit outgoing p).symm
        | some q => exact Iff.rfl

theorem terminal_port_block_strong {I : B → B → Prop} {F : Option C → Option C → Prop}
    (inner : Strong I) (entry exit : B) :
    ∀ p q, terminalPortBlock p → terminalPortBlock q →
      Reach (inside (terminalPortRelation I F entry exit) terminalPortBlock) p q := by
  intro p q pIn qIn
  cases p with
  | inl p =>
      cases q with
      | inl q => exact reach_map Sum.inl (fun _ _ edge => ⟨True.intro, True.intro, edge⟩) (inner p q)
      | inr q => exact False.elim qIn
  | inr p => exact False.elim pIn

/-- Both validity inputs are independently constructed graph classes;
ambient reducibility is a consequence of port substitution. -/
theorem terminal_port_every_header (innerVertices : FiniteListing B) (outerVertices : FiniteListing C)
    {I : B → B → Prop} {F : Option C → Option C → Prop} {entry b exit : B} {a : C}
    (inner : TwoRootTerminal I entry b) (outer : TwoRootTerminal F (some a) none)
    (allowed : exit = entry ∨ I exit entry) :
    ∀ root, T1T2Collapse (terminalPortRelation I F entry exit) root := by
  let vertices := sumListing innerVertices outerVertices
  let E := terminalPortRelation I F entry exit
  have innerEverywhere := two_root_terminal_every_header innerVertices inner
  have outerEverywhere := two_root_terminal_every_header (optionVertexListing outerVertices) outer
  have outgoing := terminal_outer_has_exit outer.strong outer.loopless a
  have augmented := allowed_return_every_header (exits := fun v => v = exit) innerVertices inner.strong innerEverywhere
    (show exit = exit from rfl) (fun _ same => same) allowed
  have returns := graph_iso_every_header
    (optionVertexListing (subtypeListing vertices terminalPortBlock))
    (terminalReturnGraphIso I F entry exit outgoing)
    (entry_return_strong inner.strong entry ⟨exit, rfl⟩) augmented
  have quotient := graph_iso_every_header
    (optionVertexListing (subtypeListing vertices (fun v => ¬ terminalPortBlock v)))
    (terminalBlockQuotientIso I F entry exit outer.loopless).symm outer.strong outerEverywhere
  have insideHU := iso_hu (terminalInnerGraphIso I F entry exit) (collapse_hu inner.atFirst)
  exact common_entry_everywhere_assembly vertices ⟨Sum.inl entry, True.intro⟩
    (terminal_port_strong inner.strong outer.strong outer.loopless entry exit)
    (terminal_port_block_strong inner.strong entry exit) (terminal_port_common_entry entry exit)
    insideHU quotient returns

theorem terminal_port_ordinary (innerVertices : FiniteListing B) (outerVertices : FiniteListing C)
    {I : B → B → Prop} {F : Option C → Option C → Prop} {entry b exit : B} {a : C}
    (inner : TwoRootTerminal I entry b) (outer : TwoRootTerminal F (some a) none) :
    ∀ v : Sum B C, v ≠ Sum.inr a → v ≠ Sum.inl b →
      AtLeastTwoPredecessors (terminalPortRelation I F entry exit) v := by
  classical
  intro v notA notB
  cases v with
  | inl v =>
      have notBVal : v ≠ b := fun same => notB (congrArg Sum.inl same)
      by_cases atEntry : v = entry
      · subst v
        obtain ⟨p, pEdge, _⟩ := (two_root_terminal_mark_predecessors innerVertices inner).1
        obtain ⟨q, qEdge, _⟩ := (two_root_terminal_mark_predecessors (optionVertexListing outerVertices) outer).2
        cases q with
        | none => exact False.elim (outer.loopless none qEdge)
        | some q =>
            exact ⟨Sum.inl p, Sum.inr q, pEdge,
              (show terminalPortRelation I F entry exit (Sum.inr q) (Sum.inl entry) from ⟨rfl, qEdge⟩),
              by simp⟩
      · obtain ⟨p, q, pEdge, qEdge, different⟩ := inner.ordinary v atEntry notBVal
        exact ⟨Sum.inl p, Sum.inl q, pEdge, qEdge, fun same => different (Sum.inl.inj same)⟩
  | inr v =>
      have notAVal : some v ≠ some a := fun same => notA (congrArg Sum.inr (Option.some.inj same))
      obtain ⟨p, q, pEdge, qEdge, different⟩ := outer.ordinary (some v) notAVal (by simp)
      have first : p ≠ some v := fun same => outer.loopless (some v) (same ▸ pEdge)
      have second : q ≠ some v := fun same => outer.loopless (some v) (same ▸ qEdge)
      exact ⟨terminalSourcePort exit p, terminalSourcePort exit q,
        terminal_port_external_edge first pEdge, terminal_port_external_edge second qEdge,
        fun same => different ((terminal_source_port_label exit p).symm.trans
          ((congrArg terminalPortLabel same).trans (terminal_source_port_label exit q)))⟩

theorem terminal_port_terminal (innerVertices : FiniteListing B) (outerVertices : FiniteListing C)
    {I : B → B → Prop} {F : Option C → Option C → Prop} {entry b exit : B} {a : C}
    (inner : TwoRootTerminal I entry b) (outer : TwoRootTerminal F (some a) none)
    (allowed : exit = entry ∨ I exit entry) :
    TwoRootTerminal (terminalPortRelation I F entry exit) (Sum.inr a) (Sum.inl b) := by
  have everywhere := terminal_port_every_header innerVertices outerVertices inner outer allowed
  exact ⟨by simp, terminal_port_loopless inner.loopless outer.loopless entry exit,
    terminal_port_strong inner.strong outer.strong outer.loopless entry exit,
    everywhere _, everywhere _, terminal_port_ordinary innerVertices outerVertices inner outer⟩

end ReducibleFlow.Formal

