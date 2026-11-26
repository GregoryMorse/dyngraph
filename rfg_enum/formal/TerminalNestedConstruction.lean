module
public import TerminalFanConstruction

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {Q : Type w}

theorem quotient_strong_fiber_lift {E : V → V → Prop} {f : V → Q}
    (fibers : StrongFibers E f) (strong : Strong (quotientRelation E f)) : Strong E := by
  intro a b
  have path : Reach (inside (quotientRelation E f) (fun _ => True)) (f a) (f b) :=
    reach_mono (fun _ _ edge => ⟨True.intro, True.intro, edge⟩) (strong (f a) (f b))
  exact reach_mono (fun _ _ edge => edge.2.2)
    (quotient_reach_lift_inside fibers True.intro path)

theorem nested_terminal_block_strong (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (data : NestedTerminalFan vertices E a b) :
    ∀ p q, DeletedSCC E a data.anchor p → DeletedSCC E a data.anchor q →
      Reach (inside E (DeletedSCC E a data.anchor)) p q := by
  intro p q pIn qIn
  exact (reach_induced_iff ⟨p, pIn⟩ ⟨q, qIn⟩).mp (data.inner.strong _ _)

theorem nested_terminal_outer_terminal (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (data : NestedTerminalFan vertices E a b) :
    TwoRootTerminal (blockRelation E (DeletedSCC E a data.anchor))
      (some ⟨a, fun inside => inside.1 rfl⟩) none :=
  (flat_terminal_fan_converse _ data.outer).1

theorem nested_terminal_original_strong (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (data : NestedTerminalFan vertices E a b) : Strong E :=
  quotient_strong_fiber_lift (block_fibers_strong (nested_terminal_block_strong vertices data))
    (nested_terminal_outer_terminal vertices data).strong

theorem nested_terminal_original_every_header (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (data : NestedTerminalFan vertices E a b) : ∀ root, T1T2Collapse E root := by
  let S := DeletedSCC E a data.anchor
  let innerVertices := subtypeListing vertices S
  have oldEverywhere := two_root_terminal_every_header innerVertices data.inner
  have augmentedEverywhere := allowed_return_every_header innerVertices data.inner.strong
    oldEverywhere data.hasExit data.onlyExit data.allowedExit
  have returns : ∀ root, T1T2Collapse (returnRelation E S data.entry) root := by
    rw [return_relation_entry_return_eq]
    exact augmentedEverywhere
  have outer := nested_terminal_outer_terminal vertices data
  exact common_entry_everywhere_assembly vertices data.entry
    (nested_terminal_original_strong vertices data) (nested_terminal_block_strong vertices data)
    data.commonEntry (collapse_hu data.inner.atFirst)
    (two_root_terminal_every_header (optionVertexListing (subtypeListing vertices (fun v => ¬ S v))) outer)
    returns

theorem nested_terminal_original_ordinary (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (data : NestedTerminalFan vertices E a b) :
    ∀ v, v ≠ a → v ≠ b → AtLeastTwoPredecessors E v := by
  classical
  let S := DeletedSCC E a data.anchor
  have strong := nested_terminal_original_strong vertices data
  have outer := nested_terminal_outer_terminal vertices data
  intro v notA notB
  by_cases member : S v
  · by_cases atEntry : v = data.entry.val
    · obtain ⟨p, q, pOut, qIn, edge, _⟩ := first_entry (strong a v)
        (show ¬ S a from fun inside => inside.1 rfl) member
      have target : q = data.entry.val := data.commonEntry p q pOut qIn edge
      obtain ⟨old, oldEdge, _⟩ := (two_root_terminal_mark_predecessors
        (subtypeListing vertices S) data.inner).1
      refine ⟨p, old.val, ?_, ?_, ?_⟩
      · exact target.trans atEntry.symm ▸ edge
      · exact atEntry.symm ▸ oldEdge
      · exact fun same => pOut (same.symm ▸ old.property)
    · have first : (⟨v, member⟩ : {v // S v}) ≠ data.entry :=
        fun same => atEntry (congrArg Subtype.val same)
      have second : (⟨v, member⟩ : {v // S v}) ≠ ⟨b, data.second⟩ :=
        fun same => notB (congrArg Subtype.val same)
      obtain ⟨p, q, pEdge, qEdge, different⟩ := data.inner.ordinary ⟨v, member⟩ first second
      exact ⟨p.val, q.val, pEdge, qEdge, fun same => different (Subtype.ext same)⟩
  · have first : (some ⟨v, member⟩ : Option {v // ¬ S v}) ≠ some ⟨a, fun inside => inside.1 rfl⟩ :=
      fun same => notA (congrArg Subtype.val (Option.some.inj same))
    obtain ⟨p, q, pEdge, qEdge, different⟩ := outer.ordinary (some ⟨v, member⟩) first (by simp)
    obtain ⟨oldP, incomingP, imageP⟩ := block_quotient_incoming_lift ⟨v, member⟩ pEdge
    obtain ⟨oldQ, incomingQ, imageQ⟩ := block_quotient_incoming_lift ⟨v, member⟩ qEdge
    exact ⟨oldP, oldQ, incomingP, incomingQ,
      fun same => different (imageP.symm.trans ((congrArg (blockVertex S) same).trans imageQ))⟩

theorem nested_terminal_fan_converse (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (data : NestedTerminalFan vertices E a b) : TwoRootTerminal E a b := by
  have everywhere := nested_terminal_original_every_header vertices data
  exact ⟨fun same => data.second.1 same.symm, data.loopless,
    nested_terminal_original_strong vertices data, everywhere a, everywhere b,
    nested_terminal_original_ordinary vertices data⟩

theorem nested_terminal_fan_nonflat (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (data : NestedTerminalFan vertices E a b) : ¬ Acyclic (deleteVertex E a) := by
  intro flat
  have mapping : ∀ p q : {v // DeletedSCC E a data.anchor v},
      inducedRelation E (DeletedSCC E a data.anchor) p q → deleteVertex E a p.val q.val :=
    fun p q edge => ⟨p.property.1, q.property.1, edge⟩
  exact data.entryDistinct (acyclic_reach_antisymm flat
    (reach_map Subtype.val mapping (data.inner.strong data.entry ⟨b, data.second⟩))
    (reach_map Subtype.val mapping (data.inner.strong ⟨b, data.second⟩ data.entry)))

theorem terminal_fan_decomposition_iff (vertices : FiniteListing V) (E : V → V → Prop) (a b : V) :
    TwoRootTerminal E a b ↔
      FlatTerminalFan vertices E a b ∨ Nonempty (NestedTerminalFan vertices E a b) := by
  constructor
  · exact two_root_terminal_fan_dichotomy vertices
  · intro shape
    rcases shape with flat | nested
    · exact (flat_terminal_fan_converse vertices flat).1
    · obtain ⟨data⟩ := nested
      exact nested_terminal_fan_converse vertices data

end ReducibleFlow.Formal

