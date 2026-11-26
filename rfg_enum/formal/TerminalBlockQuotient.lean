module
public import TerminalSCCExits

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem block_incoming_label_injective {E : V → V → Prop} {S : V → Prop} {u v p q : V}
    (outside : ¬ S v) (onlyExit : ∀ x y, S x → ¬ S y → E x y → x = u)
    (first : E p v) (second : E q v) (same : blockVertex S p = blockVertex S q) : p = q := by
  classical
  by_cases inside : S p
  · have qInside := block_vertex_none.mp (same.symm.trans (block_vertex_none.mpr inside))
    exact (onlyExit p v inside outside first).trans (onlyExit q v qInside outside second).symm
  · exact (block_vertex_eq_some.mp (same.symm.trans (block_vertex_some S ⟨p, inside⟩))).symm

theorem block_original_incoming_edge {E : V → V → Prop} {S : V → Prop} {p v : V}
    (loopless : Loopless E) (outside : ¬ S v) (edge : E p v) :
    blockRelation E S (blockVertex S p) (some ⟨v, outside⟩) := by
  refine ⟨?_, p, v, rfl, block_vertex_some S ⟨v, outside⟩, edge⟩
  intro equal
  have atV : p = v := block_vertex_eq_some.mp equal
  exact loopless v (atV ▸ edge)

theorem block_quotient_incoming_lift {E : V → V → Prop} {S : V → Prop}
    {q : Option {v // ¬ S v}} (v : {v // ¬ S v}) (edge : blockRelation E S q (some v)) :
    ∃ p, E p v.val ∧ blockVertex S p = q := by
  obtain ⟨_, p, w, source, target, old⟩ := edge
  have same := block_vertex_eq_some.mp target
  exact ⟨p, same ▸ old, source⟩

theorem block_quotient_strong {E : V → V → Prop} {S : V → Prop}
    (strong : Strong E) (nonempty : ∃ v, S v) : Strong (blockRelation E S) := by
  intro p q
  obtain ⟨a, first⟩ := block_vertex_onto nonempty p
  obtain ⟨b, second⟩ := block_vertex_onto nonempty q
  have path := quotient_reach_projection (f := blockVertex S) (strong a b)
  change Reach (quotientRelation E (blockVertex S)) p q
  simpa only [first, second] using path

theorem two_root_terminal_block_quotient (vertices : FiniteListing V) {E : V → V → Prop}
    {S : V → Prop} {a b u : V} (terminal : TwoRootTerminal E a b) (outside : ¬ S a)
    (second : S b) (blockStrong : ∀ p q, S p → S q → Reach (inside E S) p q)
    (onlyExit : ∀ p q, S p → ¬ S q → E p q → p = u) :
    TwoRootTerminal (blockRelation E S) (some ⟨a, outside⟩) none := by
  classical
  refine ⟨by simp, fun v edge => edge.1 rfl,
    block_quotient_strong terminal.strong ⟨b, second⟩, ?_, ?_, ?_⟩
  · have first := strong_block_quotient_reducible vertices.elements vertices.complete ⟨b, second⟩
      blockStrong (terminal.strong a) terminal.atFirst
    simpa only [block_vertex_some S ⟨a, outside⟩] using first
  · have other := strong_block_quotient_reducible vertices.elements vertices.complete ⟨b, second⟩
      blockStrong (terminal.strong b) terminal.atSecond
    simpa only [block_vertex_none.mpr second] using other
  · intro v notFirst notSecond
    cases v with
    | none => exact False.elim (notSecond rfl)
    | some v =>
        have notA : v.val ≠ a := fun eq => notFirst (congrArg some (Subtype.ext eq))
        have notB : v.val ≠ b := fun eq => v.property (eq ▸ second)
        obtain ⟨p, q, pEdge, qEdge, different⟩ := terminal.ordinary v.val notA notB
        exact ⟨blockVertex S p, blockVertex S q,
          block_original_incoming_edge terminal.loopless v.property pEdge,
          block_original_incoming_edge terminal.loopless v.property qEdge,
          fun eq => different (block_incoming_label_injective v.property onlyExit pEdge qEdge eq)⟩

/-- Once the sole nontrivial deleted-root SCC is contracted, the
deleted-root quotient is genuinely acyclic. A hypothetical quotient
cycle lifts to a second nontrivial old SCC and contradicts the unique
region certificate. -/
theorem block_quotient_flat_unique_deleted_scc {E : V → V → Prop} {a t : V}
    (_away : t ≠ a)
    (onlyBlock : ∀ w, w ≠ a → (∃ v, DeletedSCC E a w v ∧ v ≠ w) →
      DeletedSCC E a w = DeletedSCC E a t) :
    Acyclic (deleteVertex (blockRelation E (DeletedSCC E a t))
      (some ⟨a, fun inside => inside.1 rfl⟩)) := by
  let S := DeletedSCC E a t
  let root : Option {v // ¬ S v} := some ⟨a, fun inside => inside.1 rfl⟩
  have rootImage : blockVertex S a = root := block_vertex_some S ⟨a, fun inside => inside.1 rfl⟩
  have strong : ∀ p q, S p → S q → Reach (inside E S) p q :=
    fun _ _ first second => deleted_scc_strong first second
  intro C D edge back
  obtain ⟨different, p, q, pImage, qImage, old⟩ := edge.2.2
  have pAway : p ≠ a := fun eq => edge.1 (pImage.symm.trans ((congrArg (blockVertex S) eq).trans rootImage))
  have qAway : q ≠ a := fun eq => edge.2.1 (qImage.symm.trans ((congrArg (blockVertex S) eq).trans rootImage))
  have restricted : Reach (inside (blockRelation E S) (fun v => v ≠ root)) D C :=
    reach_mono (fun _ _ step => ⟨step.1, step.2.1, step.2.2⟩) back
  have qOutsideRoot : blockVertex S q ≠ root := fun eq => edge.2.1 (qImage.symm.trans eq)
  have lifted := quotient_reach_lift_inside (C := fun v => v ≠ root)
    (block_fibers_strong strong) qOutsideRoot
    (show Reach (inside (blockRelation E S) (fun v => v ≠ root)) (blockVertex S q) (blockVertex S p)
      from qImage.symm ▸ pImage.symm ▸ restricted)
  have oldBack : Reach (deleteVertex E a) q p := by
    apply reach_mono _ lifted
    intro x y step
    exact ⟨fun eq => step.1 ((congrArg (blockVertex S) eq).trans rootImage),
      fun eq => step.2.1 ((congrArg (blockVertex S) eq).trans rootImage), step.2.2⟩
  have same : SameSCC (deleteVertex E a) p q := ⟨reach_edge ⟨pAway, qAway, old⟩, oldBack⟩
  have notSame : q ≠ p := fun eq => different (pImage.symm.trans ((congrArg (blockVertex S) eq).symm.trans qImage))
  have region := onlyBlock p pAway ⟨q, ⟨qAway, same⟩, notSame⟩
  have pIn : S p := by
    change DeletedSCC E a t p
    rw [← region]
    exact ⟨pAway, sameSCC_refl _ p⟩
  have qIn : S q := by
    change DeletedSCC E a t q
    rw [← region]
    exact ⟨qAway, same⟩
  exact different (pImage.symm.trans ((block_vertex_none.mpr pIn).trans
    ((block_vertex_none.mpr qIn).symm.trans qImage)))

end ReducibleFlow.Formal

