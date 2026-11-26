module
public import ConePartition

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

structure ConeEscapeTargets (E : V → V → Prop) (h : V) where
  target : V → V
  root : target h = h
  outside : ∀ x, x ≠ h → ¬ DominatorCone E h x (target x)
  carrier : ∀ x, x ≠ h → ∃ a, DominatorCone E h x a ∧ E a (target x)
  unique : ∀ x, x ≠ h → ∀ a d, DominatorCone E h x a →
    ¬ DominatorCone E h x d → E a d → d = target x

noncomputable def canonicalConeEscapes {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (everywhere : ∀ root, T1T2Collapse E root) : ConeEscapeTargets E h := by
  classical
  let target : V → V := fun x => if different : x ≠ h then
    Classical.choose (flat_cone_escape_target vertices complete strong flat everywhere different) else h
  refine { target := target, root := ?_, outside := ?_, carrier := ?_, unique := ?_ }
  · simp [target]
  · intro x different
    simp only [target, dif_pos different]
    exact root_scc_outside_cone different
      (Classical.choose_spec (flat_cone_escape_target vertices complete strong flat everywhere different)).1
  · intro x different
    simp only [target, dif_pos different]
    exact (Classical.choose_spec (flat_cone_escape_target vertices complete strong flat everywhere different)).2.1
  · intro x different a d ha hd edge
    simp only [target, dif_pos different]
    exact (Classical.choose_spec (flat_cone_escape_target vertices complete strong flat everywhere different)).2.2
      a d ha hd edge

theorem cone_escape_targets_unique {E : V → V → Prop} {h : V}
    (first second : ConeEscapeTargets E h) : first.target = second.target := by
  funext x
  by_cases same : x = h
  · subst x
    exact first.root.trans second.root.symm
  · obtain ⟨a, ha, edge⟩ := first.carrier x same
    exact second.unique x same a (first.target x) ha (first.outside x same) edge

/-- UP is represented by `none`; an ordinary focus is its sibling root.
The old root is treated as a sentinel with resolved escape target itself. -/
noncomputable def coneFocus {E : V → V → Prop} {h : V}
    (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h) (x : V) : Option V := by
  classical
  exact if escapes.target x = h ∨ ¬ DominatorCone E h (parents.parent x) (escapes.target x)
    then none else some (escapes.target x)

theorem focus_some_iff {E : V → V → Prop} {h x y : V}
    (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h) :
    coneFocus parents escapes x = some y ↔ escapes.target x = y ∧
      escapes.target x ≠ h ∧ DominatorCone E h (parents.parent x) (escapes.target x) := by
  classical
  by_cases up : escapes.target x = h ∨ ¬ DominatorCone E h (parents.parent x) (escapes.target x)
  · simp only [coneFocus, if_pos up]
    constructor
    · intro impossible
      cases impossible
    · intro ⟨_, notRoot, inside⟩
      rcases up with same | outside
      · exact False.elim (notRoot same)
      · exact False.elim (outside inside)
  · have data : escapes.target x ≠ h ∧ DominatorCone E h (parents.parent x) (escapes.target x) := by
      exact ⟨fun same => up (Or.inl same), Classical.byContradiction (fun outside => up (Or.inr outside))⟩
    simp only [coneFocus, if_neg up, Option.some.injEq]
    exact ⟨fun same => ⟨same, data⟩, fun witness => witness.1⟩

theorem escape_not_parent {E : V → V → Prop} {h x : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h)
    (different : x ≠ h) (parentNe : parents.parent x ≠ h) :
    escapes.target x ≠ parents.parent x := by
  intro same
  obtain ⟨a, ha, edge⟩ := escapes.carrier x different
  have insideParent := dominates_trans (parents.strict x different).1 ha
  have path := cone_reachable_avoiding_root parentNe (strong h a) insideParent
  have aNe : a ≠ h := fun eq => dominator_cone_excludes_root different (eq ▸ ha)
  exact flat a (parents.parent x) ⟨aNe, parentNe, same ▸ edge⟩ path

/-- The focus of a child cone, when not UP, is exactly a different child
root at the same assembly level. -/
theorem focus_is_sibling {E : V → V → Prop} {h x y : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h)
    (different : x ≠ h) (focus : coneFocus parents escapes x = some y) :
    DominatorChild parents (parents.parent x) y ∧ y ≠ x := by
  obtain ⟨targetEq, notRoot, inParent⟩ := focus_some_iff parents escapes |>.mp focus
  have parentNe : escapes.target x ≠ parents.parent x := by
    by_cases same : parents.parent x = h
    · simpa only [same] using notRoot
    · exact escape_not_parent strong flat parents escapes different same
  obtain ⟨c, child, targetIn, _⟩ := cone_child_partition vertices complete (strong h) parents inParent parentNe
  obtain ⟨a, carrierIn, edge⟩ := escapes.carrier x different
  have xChild : DominatorChild parents (parents.parent x) x := ⟨different, rfl⟩
  have carrierOutside : ¬ DominatorCone E h c a := by
    intro member
    have same := sibling_cones_disjoint (strong h) parents xChild child carrierIn member
    exact escapes.outside x different (same.symm ▸ targetIn)
  have targetIsRoot := cone_common_entry a (escapes.target x) carrierOutside targetIn edge
  have yIsRoot : y = c := targetEq.symm.trans targetIsRoot
  have yNe : y ≠ x := by
    intro same
    exact escapes.outside x different (by rw [targetEq, same]; exact dominator_cone_self E h x)
  exact ⟨yIsRoot.symm ▸ child, yNe⟩

/-- UP copies the parent's resolved target; at the top this is the
sentinel h. This is the additive resolution rule in the grammar. -/
theorem focus_up_resolves {E : V → V → Prop} {h x : V}
    (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h)
    (different : x ≠ h) (up : coneFocus parents escapes x = none) :
    escapes.target x = escapes.target (parents.parent x) := by
  classical
  have reason : escapes.target x = h ∨ ¬ DominatorCone E h (parents.parent x) (escapes.target x) := by
    by_cases reason : escapes.target x = h ∨ ¬ DominatorCone E h (parents.parent x) (escapes.target x)
    · exact reason
    · simp only [coneFocus, if_neg reason] at up
      cases up
  by_cases parentRoot : parents.parent x = h
  · rw [parentRoot, escapes.root]
    rcases reason with same | outside
    · exact same
    · exact False.elim (outside (by rw [parentRoot]; exact dominates_root E h (escapes.target x)))
  · obtain ⟨a, member, edge⟩ := escapes.carrier x different
    have inParent := dominates_trans (parents.strict x different).1 member
    have outParent : ¬ DominatorCone E h (parents.parent x) (escapes.target x) := by
      rcases reason with same | outside
      · rw [same]
        exact dominator_cone_excludes_root parentRoot
      · exact outside
    exact escapes.unique (parents.parent x) parentRoot a (escapes.target x) inParent outParent edge

def FocusArc {E : V → V → Prop} {h : V}
    (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h) (x y : V) : Prop :=
  x ≠ h ∧ coneFocus parents escapes x = some y

theorem focus_arc_path {E : V → V → Prop} {h x y : V}
    (strong : Strong E) (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h)
    (edge : FocusArc parents escapes x y) : Reach (deleteVertex E h) x y := by
  obtain ⟨targetEq, targetNe, _⟩ := (focus_some_iff parents escapes).mp edge.2
  obtain ⟨a, ha, escape⟩ := escapes.carrier x edge.1
  have first := cone_reachable_avoiding_root edge.1 (strong h a) ha
  have sourceNe : a ≠ h := fun same => dominator_cone_excludes_root edge.1 (same ▸ ha)
  have last : E a y := targetEq ▸ escape
  exact .tail first ⟨sourceNe, targetEq ▸ targetNe, last⟩

/-- Every sibling focus digraph is acyclic. In fact the union of all
non-UP focus arcs is acyclic, proved by their actual flat-graph lifts. -/
theorem focus_arcs_acyclic {E : V → V → Prop} {h : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h) :
    Acyclic (FocusArc parents escapes) := by
  intro x y edge back
  obtain ⟨targetEq, targetNe, _⟩ := (focus_some_iff parents escapes).mp edge.2
  obtain ⟨a, ha, last⟩ := escapes.carrier x edge.1
  have first := cone_reachable_avoiding_root edge.1 (strong h a) ha
  have reversePath : Reach (deleteVertex E h) y x :=
    reach_lift id (fun _ _ e => focus_arc_path strong parents escapes e) back
  have sourceNe : a ≠ h := fun same => dominator_cone_excludes_root edge.1 (same ▸ ha)
  exact flat a y ⟨sourceNe, targetEq ▸ targetNe, targetEq ▸ last⟩ (reach_trans reversePath first)

end ReducibleFlow.Formal

