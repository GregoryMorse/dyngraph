module
public import FlatDirect

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem flat_outgoing_classification {E : V → V → Prop} {h x y : V}
    (flow : Flow E h) (flat : Acyclic (deleteVertex E h))
    (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h)
    (different : x ≠ h) (edge : E x y) :
    DominatorChild parents x y ∨ y = escapes.target x := by
  by_cases inside : DominatorCone E h x y
  · have targetNe : y ≠ x := by
      intro same
      subst y
      exact flat x x ⟨different, different, edge⟩ .refl
    exact Or.inl (cone_root_edge_is_child flow parents inside targetNe edge)
  · exact Or.inr (escapes.unique x different x y (dominator_cone_self E h x) inside edge)

/-- Every original edge is recovered from the direct-set bits and one
possible escape bit per non-root vertex. There are no omitted cross edges. -/
theorem flat_edge_reconstruction {E : V → V → Prop} {h x y : V}
    (flow : Flow E h) (flat : Acyclic (deleteVertex E h)) (loopless : ∀ v, ¬ E v v)
    (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h) :
    E x y ↔ (DominatorChild parents x y ∧ E x y) ∨
      (x ≠ h ∧ E x (escapes.target x) ∧ y = escapes.target x) := by
  constructor
  · intro edge
    by_cases root : x = h
    · subst x
      have targetNe : y ≠ h := fun same => loopless h (same ▸ edge)
      exact Or.inl ⟨cone_root_edge_is_child flow parents (dominates_root E h y) targetNe edge, edge⟩
    · rcases flat_outgoing_classification flow flat parents escapes root edge with child | target
      · exact Or.inl ⟨child, edge⟩
      · exact Or.inr ⟨root, target ▸ edge, target⟩
  · intro encoded
    rcases encoded with ⟨_, edge⟩ | ⟨_, edge, target⟩
    · exact edge
    · exact target.symm ▸ edge

theorem childless_escape_bit_forced {E : V → V → Prop} {h x : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h)
    (different : x ≠ h) (childless : ∀ c, ¬ DominatorChild parents x c) :
    E x (escapes.target x) := by
  obtain ⟨xs, path⟩ := reach_has_path (strong x h)
  cases path with
  | nil => exact False.elim (different rfl)
  | @cons _ y _ ys edge _ _ =>
    rcases flat_outgoing_classification (strong h) flat parents escapes different edge with child | target
    · exact False.elim (childless y child)
    · exact target ▸ edge

/-- All constraints of the extraction direction of the cone-focus
grammar, plus its exact edge reconstruction. The independent-constructor
inverse remains a distinct obligation and is not asserted here. -/
theorem flat_decomposition_data {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (loopless : ∀ v, ¬ E v v)
    (everywhere : ∀ root, T1T2Collapse E root) :
    ∃ (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h),
      Acyclic (ParentArc parents) ∧ Flow (ParentArc parents) h ∧
      Acyclic (FocusArc parents escapes) ∧
      (∀ x y, x ≠ h → coneFocus parents escapes x = some y →
        DominatorChild parents (parents.parent x) y ∧ y ≠ x) ∧
      (∀ x, x ≠ h → coneFocus parents escapes x = none →
        escapes.target x = escapes.target (parents.parent x)) ∧
      (∀ p c, DominatorChild parents p c → E p c ∨
        ∃ d e, DominatorChild parents p d ∧ DominatorChild parents p e ∧ d ≠ e ∧
          coneFocus parents escapes d = some c ∧ coneFocus parents escapes e = some c) ∧
      (∀ p c, DominatorChild parents p c → DirectFocusReachable parents escapes p c) ∧
      (∀ x, x ≠ h → (∀ c, ¬ DominatorChild parents x c) → E x (escapes.target x)) ∧
      (∀ x y, E x y ↔ (DominatorChild parents x y ∧ E x y) ∨
        (x ≠ h ∧ E x (escapes.target x) ∧ y = escapes.target x)) := by
  let parents := canonicalDominatorParents vertices complete (strong h)
  let escapes := canonicalConeEscapes vertices complete strong flat everywhere
  exact ⟨parents, escapes, parent_arcs_acyclic (strong h) parents,
    parent_tree_flow vertices complete (strong h) parents,
    focus_arcs_acyclic strong flat parents escapes,
    fun _ _ different focus => focus_is_sibling vertices complete strong flat parents escapes different focus,
    fun _ different up => focus_up_resolves parents escapes different up,
    fun _ _ child => direct_or_two_foci vertices complete (strong h) parents escapes child,
    fun _ _ child => direct_focus_reachable vertices complete strong parents escapes child,
    fun _ different childless => childless_escape_bit_forced strong flat parents escapes different childless,
    fun _ _ => flat_edge_reconstruction (strong h) flat loopless parents escapes⟩

end ReducibleFlow.Formal

