module
public import TerminalIndegrees

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Exact flat-fan edges on the original labels, together with the
Hamiltonian order of all labels other than the first protected mark. -/
def FlatTerminalFan (vertices : FiniteListing V) (E : V → V → Prop) (a b : V) : Prop :=
  ∃ (away : b ≠ a), ∃ z xs,
    Path (rootComplementRelation E a) ⟨b, away⟩ xs z ∧
    (xs ++ [z]).Perm (subtypeListing vertices (fun v => v ≠ a)).elements ∧
    ∀ p q, E p q ↔ fanRelation xs z ((splitRootLabels a).forward p) ((splitRootLabels a).forward q)

/-- A canonical nonflat terminal decomposition. The block is an actual
nontrivial deleted-root SCC, not an arbitrarily supplied region. -/
structure NestedTerminalFan (vertices : FiniteListing V) (E : V → V → Prop) (a b : V) where
  loopless : Loopless E
  anchor : V
  anchorAway : anchor ≠ a
  entry : {v // DeletedSCC E a anchor v}
  second : DeletedSCC E a anchor b
  entryDistinct : entry.val ≠ b
  commonEntry : ∀ p q, ¬ DeletedSCC E a anchor p → DeletedSCC E a anchor q → E p q → q = entry.val
  inner : TwoRootTerminal (inducedRelation E (DeletedSCC E a anchor)) entry ⟨b, second⟩
  onlyBlock : ∀ w, w ≠ a → (∃ v, DeletedSCC E a w v ∧ v ≠ w) →
    DeletedSCC E a w = DeletedSCC E a anchor
  exit : {v // DeletedSCC E a anchor v}
  hasExit : ∃ w, ¬ DeletedSCC E a anchor w ∧ E exit.val w
  onlyExit : ∀ v : {v // DeletedSCC E a anchor v},
    (∃ w, ¬ DeletedSCC E a anchor w ∧ E v.val w) → v = exit
  allowedExit : exit = entry ∨ inducedRelation E (DeletedSCC E a anchor) exit entry
  outer : FlatTerminalFan
    (optionVertexListing (subtypeListing vertices (fun v => ¬ DeletedSCC E a anchor v)))
    (blockRelation E (DeletedSCC E a anchor))
    (some ⟨a, fun inside => inside.1 rfl⟩) none

theorem two_root_terminal_flat_shape (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (terminal : TwoRootTerminal E a b) (flat : Acyclic (deleteVertex E a)) :
    FlatTerminalFan vertices E a b :=
  ⟨Ne.symm terminal.distinct, two_root_terminal_flat_fan vertices terminal flat⟩

theorem two_root_terminal_nested_shape (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (terminal : TwoRootTerminal E a b) (nonflat : ¬ Acyclic (deleteVertex E a)) :
    Nonempty (NestedTerminalFan vertices E a b) := by
  obtain ⟨t, e, member, second, away, different, entry, nested, onlyBlock,
    p, u, pEdge, _, exitU, onlyExit, allowed⟩ :=
    two_root_terminal_nonflat_exit_step vertices terminal nonflat
  let S := DeletedSCC E a t
  have blockStrong : ∀ p q, S p → S q → Reach (inside E S) p q :=
    fun _ _ first second => deleted_scc_strong first second
  have onlySource : ∀ x y, S x → ¬ S y → E x y → x = u.val := by
    intro x y inside outside edge
    exact congrArg Subtype.val (onlyExit ⟨x, inside⟩ ⟨y, outside, edge⟩)
  have quotientTerminal := two_root_terminal_block_quotient vertices terminal
    (show ¬ S a from fun inside => inside.1 rfl) second blockStrong onlySource
  have quotientFlat := block_quotient_flat_unique_deleted_scc away onlyBlock
  refine ⟨⟨terminal.loopless, t, away, ⟨e, member⟩, second, different, entry, nested, onlyBlock,
    u, exitU, onlyExit, ?_, ?_⟩⟩
  · rcases allowed with atEntry | atPredecessor
    · exact Or.inl atEntry
    · exact Or.inr (atPredecessor.symm ▸ pEdge)
  · exact two_root_terminal_flat_shape
      (optionVertexListing (subtypeListing vertices (fun v => ¬ S v))) quotientTerminal quotientFlat

theorem two_root_terminal_fan_dichotomy (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (terminal : TwoRootTerminal E a b) :
    FlatTerminalFan vertices E a b ∨ Nonempty (NestedTerminalFan vertices E a b) := by
  classical
  by_cases flat : Acyclic (deleteVertex E a)
  · exact Or.inl (two_root_terminal_flat_shape vertices terminal flat)
  · exact Or.inr (two_root_terminal_nested_shape vertices terminal flat)

theorem nested_terminal_block_canonical (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (first second : NestedTerminalFan vertices E a b) :
    DeletedSCC E a first.anchor = DeletedSCC E a second.anchor := by
  classical
  apply Eq.symm
  apply first.onlyBlock second.anchor second.anchorAway
  by_cases atB : b = second.anchor
  · exact ⟨second.entry.val, second.entry.property,
      fun same => second.entryDistinct (same.trans atB.symm)⟩
  · exact ⟨b, second.second, atB⟩

theorem nested_terminal_entry_canonical (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (strong : Strong E) (first second : NestedTerminalFan vertices E a b) :
    first.entry.val = second.entry.val := by
  have block := nested_terminal_block_canonical vertices first second
  apply common_entry_unique (root := a) (S := DeletedSCC E a first.anchor)
    (fun inside => inside.1 rfl) first.entry.property (strong a first.entry.val) first.commonEntry
  intro p q outside inside edge
  exact second.commonEntry p q (fun member => outside (block.symm ▸ member)) (block ▸ inside) edge

theorem nested_terminal_exit_canonical (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (first second : NestedTerminalFan vertices E a b) : first.exit.val = second.exit.val := by
  have block := nested_terminal_block_canonical vertices first second
  obtain ⟨w, outside, edge⟩ := second.hasExit
  have member : DeletedSCC E a first.anchor second.exit.val := block.symm ▸ second.exit.property
  exact (congrArg Subtype.val (first.onlyExit ⟨second.exit.val, member⟩
    ⟨w, fun inside => outside (block ▸ inside), edge⟩)).symm

theorem two_root_terminal_flat_order_canonical (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (terminal : TwoRootTerminal E a b) (flat : Acyclic (deleteVertex E a))
    {z w : RootComplement a} {xs ys : List (RootComplement a)}
    (first : Path (rootComplementRelation E a) ⟨b, Ne.symm terminal.distinct⟩ xs z)
    (second : Path (rootComplementRelation E a) ⟨b, Ne.symm terminal.distinct⟩ ys w)
    (firstOrder : (xs ++ [z]).Perm (subtypeListing vertices (fun v => v ≠ a)).elements)
    (secondOrder : (ys ++ [w]).Perm (subtypeListing vertices (fun v => v ≠ a)).elements) :
    z = w ∧ xs = ys :=
  hub_terminal_fan_order_unique (subtypeListing vertices (fun v => v ≠ a))
    (root_complement_flat_acyclic flat) (split_root_flat_terminal vertices terminal)
    first second firstOrder secondOrder

theorem two_root_terminal_structural_certificate (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (terminal : TwoRootTerminal E a b) :
    ExactlyOnePredecessor E a ∧ ExactlyOnePredecessor E b ∧
    (∀ v, v ≠ a → v ≠ b → ExactlyTwoPredecessors E v) ∧
    (∀ root, T1T2Collapse E root) ∧
    (FlatTerminalFan vertices E a b ∨ Nonempty (NestedTerminalFan vertices E a b)) :=
  ⟨(two_root_terminal_mark_predecessors vertices terminal).1,
    (two_root_terminal_mark_predecessors vertices terminal).2,
    fun _ first second => two_root_terminal_ordinary_predecessors vertices terminal first second,
    two_root_terminal_every_header vertices terminal,
    two_root_terminal_fan_dichotomy vertices terminal⟩

end ReducibleFlow.Formal

