module
public import TerminalPortReconstruction

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {B : Type u} {C : Type w} {V : Type u}

theorem deleted_scc_base_change {E : V → V → Prop} {a t q : V}
    (related : SameSCC (deleteVertex E a) t q) : DeletedSCC E a t = DeletedSCC E a q := by
  funext v
  apply propext
  exact ⟨fun member => ⟨member.1, sameSCC_trans (sameSCC_symm related) member.2⟩,
    fun member => ⟨member.1, sameSCC_trans related member.2⟩⟩

theorem terminal_port_block_member {v : Sum B C} (member : terminalPortBlock v) :
    ∃ p, v = Sum.inl p := by
  cases v with
  | inl p => exact ⟨p, rfl⟩
  | inr _ => exact False.elim member

def terminalActualInnerIso (E : Sum B C → Sum B C → Prop) {S : Sum B C → Prop}
    (block : S = terminalPortBlock) : GraphIso (terminalPortInner E) (inducedRelation E S) where
  forward p := ⟨Sum.inl p, block.symm ▸ True.intro⟩
  backward v := terminalInnerLabels.backward ⟨v.val, Eq.mp (congrFun block v.val) v.property⟩
  left_inverse _ := rfl
  right_inverse v := by
    apply Subtype.ext
    exact congrArg (fun value : {v : Sum B C // terminalPortBlock v} => value.val) (terminalInnerLabels.right_inverse
      ⟨v.val, Eq.mp (congrFun block v.val) v.property⟩)
  edge_iff _ _ := Iff.rfl

abbrev FixedBlockTerminalGraph (B : Type u) (C : Type w) (a : C) (b : B) :=
  {E : Sum B C → Sum B C → Prop // TwoRootTerminal E (Sum.inr a) (Sum.inl b) ∧
    ¬ Acyclic (deleteVertex E (Sum.inr a)) ∧ DeletedSCC E (Sum.inr a) (Sum.inl b) = terminalPortBlock}

theorem block_predicate_eq_terminal {E : V → V → Prop} {S T : V → Prop} (same : S = T)
    (root : V) (sourceOutside : ¬ S root) (targetOutside : ¬ T root)
    (terminal : TwoRootTerminal (blockRelation E S) (some ⟨root, sourceOutside⟩) none) :
    TwoRootTerminal (blockRelation E T) (some ⟨root, targetOutside⟩) none := by
  cases same
  exact terminal

theorem block_predicate_eq_flat {E : V → V → Prop} {S T : V → Prop} (same : S = T)
    (root : V) (sourceOutside : ¬ S root) (targetOutside : ¬ T root)
    (flat : Acyclic (deleteVertex (blockRelation E S) (some ⟨root, sourceOutside⟩))) :
    Acyclic (deleteVertex (blockRelation E T) (some ⟨root, targetOutside⟩)) := by
  cases same
  exact flat

theorem terminal_port_complete_data (innerVertices : FiniteListing B) (outerVertices : FiniteListing C)
    (a : C) (b : B) (graph : FixedBlockTerminalGraph B C a b) :
    ∃ entry exit : B,
      TwoRootTerminal (terminalPortInner graph.val) entry b ∧
      TwoRootTerminal (terminalPortOuter graph.val) (some a) none ∧
      Acyclic (deleteVertex (terminalPortOuter graph.val) (some a)) ∧
      (exit = entry ∨ terminalPortInner graph.val exit entry) ∧
      terminalPortRelation (terminalPortInner graph.val) (terminalPortOuter graph.val) entry exit = graph.val := by
  let vertices := sumListing innerVertices outerVertices
  obtain ⟨data⟩ := two_root_terminal_nested_shape vertices graph.property.1 graph.property.2.1
  let S := DeletedSCC graph.val (Sum.inr a) data.anchor
  have block : S = terminalPortBlock :=
    (deleted_scc_base_change data.second.2).trans graph.property.2.2
  have entryMember : terminalPortBlock data.entry.val := Eq.mp (congrFun block data.entry.val) data.entry.property
  have exitMember : terminalPortBlock data.exit.val := Eq.mp (congrFun block data.exit.val) data.exit.property
  obtain ⟨entry, entryValue⟩ := terminal_port_block_member entryMember
  obtain ⟨exit, exitValue⟩ := terminal_port_block_member exitMember
  have onlyEntry : ∀ p q, graph.val (Sum.inr p) (Sum.inl q) → q = entry := by
    intro p q edge
    have outside : ¬ S (Sum.inr p) := fun member => Eq.mp (congrFun block (Sum.inr p)) member
    have inside : S (Sum.inl q) := block.symm ▸ True.intro
    exact Sum.inl.inj ((data.commonEntry _ _ outside inside edge).trans entryValue)
  have onlyExit : ∀ p q, graph.val (Sum.inl p) (Sum.inr q) → p = exit := by
    intro p q edge
    have outside : ¬ S (Sum.inr q) := fun member => Eq.mp (congrFun block (Sum.inr q)) member
    have inside : S (Sum.inl p) := block.symm ▸ True.intro
    have chosen := data.onlyExit ⟨Sum.inl p, inside⟩ ⟨Sum.inr q, outside, edge⟩
    exact Sum.inl.inj ((congrArg Subtype.val chosen).trans exitValue)
  have reconstruction := terminal_port_reconstruction graph.val entry exit graph.property.1.loopless onlyEntry onlyExit
  let I := terminalPortInner graph.val
  let F := terminalPortOuter graph.val
  let innerIso := terminalActualInnerIso graph.val block
  have entryRoot : innerIso.backward data.entry = entry := by
    have forward : innerIso.forward entry = data.entry := Subtype.ext entryValue.symm
    exact (congrArg innerIso.backward forward).symm.trans (innerIso.left_inverse entry)
  have secondRoot : innerIso.backward ⟨Sum.inl b, data.second⟩ = b := by
    have forward : innerIso.forward b = ⟨Sum.inl b, data.second⟩ := Subtype.ext rfl
    exact (congrArg innerIso.backward forward).symm.trans (innerIso.left_inverse b)
  have inner := graph_iso_two_root_terminal innerVertices innerIso.symm data.inner
  have innerTerminal : TwoRootTerminal I entry b := by
    simpa only [GraphIso.symm, entryRoot, secondRoot] using inner
  have outerLoopless : Loopless F := fun v edge => edge.1 rfl
  let quotientIso : GraphIso (blockRelation graph.val terminalPortBlock) F :=
    { forward := terminalBlockQuotientLabels.forward
      backward := terminalBlockQuotientLabels.backward
      left_inverse := terminalBlockQuotientLabels.left_inverse
      right_inverse := terminalBlockQuotientLabels.right_inverse
      edge_iff := by
        intro p q
        have exactEdges := (terminalBlockQuotientIso I F entry exit outerLoopless).edge_iff p q
        change blockRelation (terminalPortRelation I F entry exit) terminalPortBlock p q ↔
          F (terminalBlockQuotientLabels.forward p) (terminalBlockQuotientLabels.forward q) at exactEdges
        rw [reconstruction] at exactEdges
        exact exactEdges }
  have outerShape := flat_terminal_fan_converse
    (optionVertexListing (subtypeListing vertices (fun v => ¬ S v))) data.outer
  have outerTerminal := outerShape.1
  have outerFlat := outerShape.2
  change TwoRootTerminal (blockRelation graph.val S) _ _ at outerTerminal
  change Acyclic (deleteVertex (blockRelation graph.val S) _) at outerFlat
  have sourceOutside : ¬ S (Sum.inr a) := fun member => member.1 rfl
  have sourceTerminal : TwoRootTerminal (blockRelation graph.val S) (some ⟨Sum.inr a, sourceOutside⟩) none := outerTerminal
  have sourceFlat : Acyclic (deleteVertex (blockRelation graph.val S) (some ⟨Sum.inr a, sourceOutside⟩)) := outerFlat
  have blockTerminal := block_predicate_eq_terminal block (Sum.inr a) sourceOutside
    (show ¬ terminalPortBlock (Sum.inr a) from fun impossible => impossible) sourceTerminal
  have blockFlat := block_predicate_eq_flat block (Sum.inr a) sourceOutside
    (show ¬ terminalPortBlock (Sum.inr a) from fun impossible => impossible) sourceFlat
  have transported := graph_iso_two_root_terminal (optionVertexListing outerVertices) quotientIso blockTerminal
  have transportedFlat := graph_iso_acyclic (quotientIso.deleted _) blockFlat
  have actualOuter : TwoRootTerminal F (some a) none := transported
  have actualFlat : Acyclic (deleteVertex F (some a)) := transportedFlat
  have allowed : exit = entry ∨ I exit entry := by
    rcases data.allowedExit with same | edge
    · exact Or.inl (Sum.inl.inj (exitValue.symm.trans ((congrArg Subtype.val same).trans entryValue)))
    · exact Or.inr (show graph.val (Sum.inl exit) (Sum.inl entry) from exitValue ▸ entryValue ▸ edge)
  exact ⟨entry, exit, innerTerminal, actualOuter, actualFlat, allowed, reconstruction⟩

end ReducibleFlow.Formal

