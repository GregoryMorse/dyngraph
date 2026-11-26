module
public import TerminalPortValidity

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {B : Type u} {C : Type w}

theorem terminal_port_label_root {v : Sum B C} {a : C} :
    terminalPortLabel v = some a ↔ v = Sum.inr a := by
  cases v with
  | inl v => simp [terminalPortLabel]
  | inr v => simp [terminalPortLabel]

theorem terminal_port_deleted_projection {I : B → B → Prop} {F : Option C → Option C → Prop}
    {entry exit : B} {a : C} : ∀ p q,
    deleteVertex (terminalPortRelation I F entry exit) (Sum.inr a) p q →
      terminalPortLabel p = terminalPortLabel q ∨
        deleteVertex F (some a) (terminalPortLabel p) (terminalPortLabel q) := by
  intro p q edge
  rcases terminal_port_edge_labels edge.2.2 with same | old
  · exact Or.inl same
  · exact Or.inr ⟨fun equal => edge.1 (terminal_port_label_root.mp equal),
      fun equal => edge.2.1 (terminal_port_label_root.mp equal), old⟩

theorem terminal_port_deleted_scc_labels {I : B → B → Prop} {F : Option C → Option C → Prop}
    {entry exit : B} {a : C} (flat : Acyclic (deleteVertex F (some a)))
    {p q : Sum B C} (same : SameSCC (deleteVertex (terminalPortRelation I F entry exit) (Sum.inr a)) p q) :
    terminalPortLabel p = terminalPortLabel q :=
  acyclic_reach_antisymm flat
    (reach_map_skipping terminalPortLabel terminal_port_deleted_projection same.1)
    (reach_map_skipping terminalPortLabel terminal_port_deleted_projection same.2)

theorem terminal_port_inner_deleted_reach {I : B → B → Prop} {F : Option C → Option C → Prop}
    {entry exit p q : B} {a : C} (path : Reach I p q) :
    Reach (deleteVertex (terminalPortRelation I F entry exit) (Sum.inr a)) (Sum.inl p) (Sum.inl q) :=
  reach_map Sum.inl (fun _ _ edge => ⟨by simp, by simp, edge⟩) path

/-- In every freely constructed nested production with a flat outer
fan, the inner vertex set really is the deleted-root SCC. No SCC
membership is assumed by the constructor. -/
theorem terminal_port_canonical_block {I : B → B → Prop} {F : Option C → Option C → Prop}
    {entry exit : B} {a : C} (strong : Strong I) (flat : Acyclic (deleteVertex F (some a)))
    (p : B) : DeletedSCC (terminalPortRelation I F entry exit) (Sum.inr a) (Sum.inl p) = terminalPortBlock := by
  funext v
  apply propext
  constructor
  · intro member
    have same := terminal_port_deleted_scc_labels flat member.2
    cases v with
    | inl v => exact True.intro
    | inr v => cases same
  · intro member
    cases v with
    | inl v => exact ⟨by simp, terminal_port_inner_deleted_reach (strong p v),
        terminal_port_inner_deleted_reach (strong v p)⟩
    | inr v => exact False.elim member

theorem terminal_port_only_nontrivial_scc {I : B → B → Prop} {F : Option C → Option C → Prop}
    {entry exit : B} {a : C} (strong : Strong I) (flat : Acyclic (deleteVertex F (some a))) :
    ∀ p, p ≠ Sum.inr a → (∃ q, DeletedSCC (terminalPortRelation I F entry exit) (Sum.inr a) p q ∧ q ≠ p) →
      DeletedSCC (terminalPortRelation I F entry exit) (Sum.inr a) p = terminalPortBlock := by
  intro p _ ⟨q, member, different⟩
  have same := terminal_port_deleted_scc_labels flat member.2
  cases p with
  | inl p => exact terminal_port_canonical_block strong flat p
  | inr p =>
      cases q with
      | inl q => cases same
      | inr q => exact False.elim (different (congrArg Sum.inr (Option.some.inj same).symm))

theorem terminal_port_nonflat {I : B → B → Prop} {F : Option C → Option C → Prop}
    {entry exit b : B} {a : C} (inner : TwoRootTerminal I entry b) :
    ¬ Acyclic (deleteVertex (terminalPortRelation I F entry exit) (Sum.inr a)) := by
  intro flat
  have equal := acyclic_reach_antisymm flat
    (terminal_port_inner_deleted_reach (inner.strong entry b))
    (terminal_port_inner_deleted_reach (inner.strong b entry))
  exact inner.distinct (Sum.inl.inj equal)

theorem terminal_port_inner_recovery (I J : B → B → Prop) (F G : Option C → Option C → Prop)
    (entry exit otherEntry otherExit : B)
    (same : terminalPortRelation I F entry exit = terminalPortRelation J G otherEntry otherExit) : I = J := by
  funext p q
  exact congrFun (congrFun same (Sum.inl p)) (Sum.inl q)

theorem terminal_port_outer_recovery (I J : B → B → Prop) (F G : Option C → Option C → Prop)
    (entry exit otherEntry otherExit : B) (first : Loopless F) (second : Loopless G)
    (same : terminalPortRelation I F entry exit = terminalPortRelation J G otherEntry otherExit) : F = G :=
  (terminal_port_quotient I F entry exit first).symm.trans
    ((congrArg (fun E => quotientRelation E terminalPortLabel) same).trans
      (terminal_port_quotient J G otherEntry otherExit second))

theorem terminal_port_exit_recovery {I J : B → B → Prop} {F G : Option C → Option C → Prop}
    {entry exit otherEntry otherExit : B} (outgoing : ∃ q, F none (some q))
    (same : terminalPortRelation I F entry exit = terminalPortRelation J G otherEntry otherExit) : exit = otherExit := by
  obtain ⟨q, edge⟩ := outgoing
  have first : terminalPortRelation I F entry exit (Sum.inl exit) (Sum.inr q) := ⟨rfl, edge⟩
  have second : terminalPortRelation J G otherEntry otherExit (Sum.inl exit) (Sum.inr q) := same ▸ first
  exact second.1

theorem terminal_outer_has_entry {F : Option C → Option C → Prop} (strong : Strong F)
    (loopless : Loopless F) (a : C) : ∃ q, F (some q) none := by
  obtain ⟨xs, walk⟩ := reach_has_walk (strong (some a) none)
  rcases walk_incoming_edge (x := none) walk (by simp) with same | incoming
  · cases same
  · obtain ⟨p, _, edge⟩ := incoming
    cases p with
    | none => exact False.elim (loopless none edge)
    | some p => exact ⟨p, edge⟩

theorem terminal_port_entry_recovery {I J : B → B → Prop} {F G : Option C → Option C → Prop}
    {entry exit otherEntry otherExit : B} (incoming : ∃ q, F (some q) none)
    (same : terminalPortRelation I F entry exit = terminalPortRelation J G otherEntry otherExit) : entry = otherEntry := by
  obtain ⟨q, edge⟩ := incoming
  have first : terminalPortRelation I F entry exit (Sum.inr q) (Sum.inl entry) := ⟨rfl, edge⟩
  have second : terminalPortRelation J G otherEntry otherExit (Sum.inr q) (Sum.inl entry) := same ▸ first
  exact second.1

theorem terminal_port_production_injective {I J : B → B → Prop} {F G : Option C → Option C → Prop}
    {entry exit otherEntry otherExit : B} (first : Loopless F) (second : Loopless G)
    (strong : Strong F) (a : C)
    (same : terminalPortRelation I F entry exit = terminalPortRelation J G otherEntry otherExit) :
    I = J ∧ F = G ∧ entry = otherEntry ∧ exit = otherExit :=
  ⟨terminal_port_inner_recovery I J F G entry exit otherEntry otherExit same,
    terminal_port_outer_recovery I J F G entry exit otherEntry otherExit first second same,
    terminal_port_entry_recovery (terminal_outer_has_entry strong first a) same,
    terminal_port_exit_recovery (terminal_outer_has_exit strong first a) same⟩

end ReducibleFlow.Formal

