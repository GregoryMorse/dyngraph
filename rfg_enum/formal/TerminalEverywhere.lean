module
public import TerminalReturnValidity
public import SubsetCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem proper_subtype_fewer_vertices (vertices : FiniteListing V) (S : V → Prop)
    (outside : ∃ v, ¬ S v) : (subtypeListing vertices S).elements.length < vertices.elements.length := by
  obtain ⟨v, notInside⟩ := outside
  have positive := finite_listing_positive (subtypeListing vertices (fun v => ¬ S v)) ⟨v, notInside⟩
  have split := subset_and_complement_size vertices S
  omega

theorem common_entry_everywhere_assembly (vertices : FiniteListing V) {E : V → V → Prop}
    {S : V → Prop} (e : {v // S v}) (strong : Strong E)
    (blockStrong : ∀ p q, S p → S q → Reach (inside E S) p q)
    (entry : ∀ p q, ¬ S p → S q → E p q → q = e.val)
    (oldEntry : HUreducible (inducedRelation E S) e)
    (outer : ∀ root, T1T2Collapse (blockRelation E S) root)
    (returns : ∀ root, T1T2Collapse (returnRelation E S e) root) : ∀ root, T1T2Collapse E root := by
  classical
  intro root
  by_cases inside : S root
  · apply (finite_collapse_iff_hu vertices.elements vertices.complete (strong root)).mpr
    exact peel_hu_sufficiency vertices.elements vertices.complete entry strong blockStrong
      (collapse_hu (outer none)) (collapse_hu (returns (some ⟨root, inside⟩)))
  · exact common_entry_unquotient_reducible vertices.elements vertices.complete entry inside
      (strong root) (hu_from_induced e oldEntry) (outer (blockVertex S root))

/-- Strict induction on the actual finite vertex listing discharges the
all-root-validity part of the terminal lemma. The proper nested SCC,
unique allowed exit and flat quotient are all derived from terminality. -/
theorem two_root_terminal_every_header_bounded (bound : Nat) (V : Type u)
    (vertices : FiniteListing V) {E : V → V → Prop} {a b : V}
    (size : vertices.elements.length ≤ bound) (terminal : TwoRootTerminal E a b) :
    ∀ root, T1T2Collapse E root := by
  classical
  induction bound using Nat.strongRecOn generalizing V with
  | ind bound ih =>
      by_cases flat : Acyclic (deleteVertex E a)
      · exact two_root_terminal_flat_every_header vertices terminal flat
      · obtain ⟨t, e, member, second, away, _, entry, nested, onlyBlock,
          p, u, pEdge, _, exitU, onlyExit, allowed⟩ :=
          two_root_terminal_nonflat_exit_step vertices terminal flat
        let S := DeletedSCC E a t
        let innerVertices := subtypeListing vertices S
        let first : {v // S v} := ⟨e, member⟩
        let other : {v // S v} := ⟨b, second⟩
        have outside : ¬ S a := fun inside => inside.1 rfl
        have decrease : innerVertices.elements.length < bound :=
          Nat.lt_of_lt_of_le (proper_subtype_fewer_vertices vertices S ⟨a, outside⟩) size
        have innerEverywhere := ih innerVertices.elements.length decrease {v // S v} innerVertices
          (a := first) (b := other) (Nat.le_refl _) nested
        have blockStrong : ∀ p q, S p → S q → Reach (inside E S) p q :=
          fun _ _ first second => deleted_scc_strong first second
        have onlySource : ∀ x y, S x → ¬ S y → E x y → x = u.val := by
          intro x y inside outside edge
          exact congrArg Subtype.val (onlyExit ⟨x, inside⟩ ⟨y, outside, edge⟩)
        have quotientTerminal := two_root_terminal_block_quotient vertices terminal outside second blockStrong onlySource
        have quotientFlat := block_quotient_flat_unique_deleted_scc away onlyBlock
        let quotientVertices := optionVertexListing (subtypeListing vertices (fun v => ¬ S v))
        have quotientEverywhere := two_root_terminal_flat_every_header quotientVertices quotientTerminal quotientFlat
        have allowedEdge : u = first ∨ inducedRelation E S u first := by
          rcases allowed with atEntry | atPredecessor
          · exact Or.inl atEntry
          · exact Or.inr (atPredecessor.symm ▸ pEdge)
        have augmentedEverywhere := allowed_return_every_header innerVertices nested.strong innerEverywhere
          exitU onlyExit allowedEdge
        have returnEverywhere : ∀ root, T1T2Collapse (returnRelation E S first) root := by
          rw [return_relation_entry_return_eq]
          exact augmentedEverywhere
        exact common_entry_everywhere_assembly vertices first terminal.strong blockStrong entry
          (collapse_hu nested.atFirst) quotientEverywhere returnEverywhere

theorem two_root_terminal_every_header (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (terminal : TwoRootTerminal E a b) : ∀ root, T1T2Collapse E root :=
  two_root_terminal_every_header_bounded vertices.elements.length V vertices (Nat.le_refl _) terminal

end ReducibleFlow.Formal

