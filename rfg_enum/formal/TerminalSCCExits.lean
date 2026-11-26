module
public import TerminalReturnExits

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem return_relation_entry_return_eq (E : V → V → Prop) (S : V → Prop)
    (e : {v // S v}) :
    returnRelation E S e = entryReturnRelation (inducedRelation E S) e
      (fun v => ∃ w, ¬ S w ∧ E v.val w) := by
  funext p q
  cases p <;> cases q <;> rfl

theorem two_root_terminal_scc_return_hu (vertices : FiniteListing V) {E : V → V → Prop}
    {a b t : V} (terminal : TwoRootTerminal E a b)
    (e : {v // DeletedSCC E a t v}) (second : DeletedSCC E a t b)
    (entry : ∀ p q, ¬ DeletedSCC E a t p → DeletedSCC E a t q → E p q → q = e.val) :
    HUreducible (returnRelation E (DeletedSCC E a t) e) (some ⟨b, second⟩) := by
  apply peel_return_hu_necessity vertices.elements vertices.complete entry terminal.strong
    (fun _ _ first second => deleted_scc_strong first second)
    (fun inside => inside.1 rfl) _ (collapse_hu terminal.atSecond)
  intro p q inside outside edge xs path
  exact (top_block_escape entry e.property inside outside edge path).2

theorem two_root_terminal_scc_exit_positions (vertices : FiniteListing V) {E : V → V → Prop}
    {a b t : V} (terminal : TwoRootTerminal E a b)
    (e : {v // DeletedSCC E a t v}) (second : DeletedSCC E a t b)
    (entry : ∀ p q, ¬ DeletedSCC E a t p → DeletedSCC E a t q → E p q → q = e.val)
    (nested : TwoRootTerminal (inducedRelation E (DeletedSCC E a t)) e ⟨b, second⟩) :
    ∃ p u : {v // DeletedSCC E a t v}, E p.val e.val ∧
      (∀ v : {v // DeletedSCC E a t v}, E v.val e.val → v = p) ∧
      (∃ w, ¬ DeletedSCC E a t w ∧ E u.val w) ∧
      (∀ v : {v // DeletedSCC E a t v}, (∃ w, ¬ DeletedSCC E a t w ∧ E v.val w) → v = u) ∧
      (u = e ∨ u = p) := by
  have valid := two_root_terminal_scc_return_hu vertices terminal e second entry
  rw [return_relation_entry_return_eq] at valid
  obtain ⟨u, uInside, w, wOutside, edge⟩ := strong_region_has_exit terminal.strong e.property
    (show ¬ DeletedSCC E a t a from fun inside => inside.1 rfl)
  exact terminal_return_exit_positions (subtypeListing vertices (DeletedSCC E a t)) nested
    ⟨⟨u, uInside⟩, w, wOutside, edge⟩ valid

/-- Canonical nested-block existence and the allowed exit positions are
now consequences of the original terminal graph. No exit or nested
terminal condition is assumed as part of the input class. -/
theorem two_root_terminal_nonflat_exit_step (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (terminal : TwoRootTerminal E a b) (nonflat : ¬ Acyclic (deleteVertex E a)) :
    ∃ t e, ∃ (member : DeletedSCC E a t e) (second : DeletedSCC E a t b),
      t ≠ a ∧ e ≠ b ∧
      (∀ p q, ¬ DeletedSCC E a t p → DeletedSCC E a t q → E p q → q = e) ∧
      TwoRootTerminal (inducedRelation E (DeletedSCC E a t)) ⟨e, member⟩ ⟨b, second⟩ ∧
      (∀ w, w ≠ a → (∃ v, DeletedSCC E a w v ∧ v ≠ w) →
        DeletedSCC E a w = DeletedSCC E a t) ∧
      ∃ p u : {v // DeletedSCC E a t v}, E p.val e ∧
        (∀ v : {v // DeletedSCC E a t v}, E v.val e → v = p) ∧
        (∃ w, ¬ DeletedSCC E a t w ∧ E u.val w) ∧
        (∀ v : {v // DeletedSCC E a t v}, (∃ w, ¬ DeletedSCC E a t w ∧ E v.val w) → v = u) ∧
        (u = ⟨e, member⟩ ∨ u = p) := by
  obtain ⟨t, e, member, second, away, distinct, entry, nested, onlyBlock⟩ :=
    two_root_terminal_nonflat_nested vertices terminal nonflat
  exact ⟨t, e, member, second, away, distinct, entry, nested, onlyBlock,
    two_root_terminal_scc_exit_positions vertices terminal ⟨e, member⟩ second entry nested⟩

end ReducibleFlow.Formal

