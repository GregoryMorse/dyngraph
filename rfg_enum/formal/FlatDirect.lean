module
public import FlatFocus

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- An entry into a child cone, other than a direct parent edge, is an
escape from a different sibling cone and therefore its focus edge. -/
theorem child_entry_is_focus {E : V → V → Prop} {h p c a : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (flow : Flow E h) (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h)
    (child : DominatorChild parents p c) (notParent : a ≠ p)
    (outside : ¬ DominatorCone E h c a) (edge : E a c) :
    ∃ d, DominatorChild parents p d ∧ DominatorCone E h d a ∧
      coneFocus parents escapes d = some c := by
  classical
  have parentIn : DominatorCone E h p a := by
    apply Classical.byContradiction
    intro absent
    have same := cone_common_entry a c absent (child_dominated parents child).1 edge
    exact (child_dominated parents child).2 same.symm
  obtain ⟨d, sibling, member, _⟩ := cone_child_partition vertices complete flow parents parentIn notParent
  have targetOut : ¬ DominatorCone E h d c := by
    intro inside
    have same := sibling_cones_disjoint flow parents sibling child inside (dominator_cone_self E h c)
    exact outside (same ▸ member)
  have targetEq := escapes.unique d sibling.1 a c member targetOut edge
  have focus : coneFocus parents escapes d = some c := by
    apply (focus_some_iff parents escapes).mpr
    refine ⟨targetEq.symm, ?_, ?_⟩
    · rw [← targetEq]
      exact child.1
    · rw [sibling.2, ← targetEq]
      exact (child_dominated parents child).1
  exact ⟨d, sibling, member, focus⟩

/-- The direct-set rule is forced by immediate domination: a child not
directly entered by its parent has at least two distinct focusing siblings.
A sole focusing sibling would itself dominate the child. -/
theorem direct_or_two_foci {E : V → V → Prop} {h p c : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (flow : Flow E h) (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h)
    (child : DominatorChild parents p c) :
    E p c ∨ ∃ d e, DominatorChild parents p d ∧ DominatorChild parents p e ∧ d ≠ e ∧
      coneFocus parents escapes d = some c ∧ coneFocus parents escapes e = some c := by
  classical
  by_cases direct : E p c
  · exact Or.inl direct
  · right
    have rootOut := dominator_cone_excludes_root (E := E) child.1
    obtain ⟨a, w, outside, inside, edge, _⟩ := first_entry (flow c) rootOut (dominator_cone_self E h c)
    have targetEq := cone_common_entry a w outside inside edge
    have entryEdge : E a c := targetEq ▸ edge
    have notParent : a ≠ p := fun same => direct (same ▸ entryEdge)
    obtain ⟨d, sibling, _, focus⟩ := child_entry_is_focus vertices complete flow parents escapes
      child notParent outside entryEdge
    have different : d ≠ c := by
      intro same
      have targetEq := (focus_some_iff parents escapes).mp focus |>.1
      exact escapes.outside d sibling.1 (by rw [targetEq, ← same]; exact dominator_cone_self E h d)
    have another : ∃ e, DominatorChild parents p e ∧ e ≠ d ∧ coneFocus parents escapes e = some c := by
      apply Classical.byContradiction
      intro noneOther
      have unique : ∀ e, DominatorChild parents p e → coneFocus parents escapes e = some c → e = d := by
        intro e he hf
        apply Classical.byContradiction
        intro different
        exact noneOther ⟨e, he, different, hf⟩
      have dominates : Dominates E h d c := by
        right
        right
        intro path
        obtain ⟨a, w, outside, inside, edge, prefixReach⟩ := first_entry path rootOut (dominator_cone_self E h c)
        have targetEq := cone_common_entry a w outside inside edge.2.2
        have actualEdge : E a c := targetEq ▸ edge.2.2
        have notParent : a ≠ p := fun same => direct (same ▸ actualEdge)
        obtain ⟨e, he, sourceIn, hf⟩ := child_entry_is_focus vertices complete flow parents escapes
          child notParent outside actualEdge
        have same := unique e he hf
        have sourceInD : DominatorCone E h d a := same ▸ sourceIn
        have avoids := deleted_reachable_outside_cone sibling.1
          (deleted_reach_endpoint_ne prefixReach (Ne.symm sibling.1)) prefixReach
        exact avoids sourceInD
      exact distinct_children_incomparable flow parents sibling child different dominates
    obtain ⟨e, second, distinct, secondFocus⟩ := another
    exact ⟨d, e, sibling, second, Ne.symm distinct, focus, secondFocus⟩

def DirectFocusReachable {E : V → V → Prop} {h : V}
    (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h) (p c : V) : Prop :=
  ∃ d, DominatorChild parents p d ∧ E p d ∧ Reach (FocusArc parents escapes) d c

/-- Actual paths inside a parent cone project to focus reachability from
its direct set. Internal child paths are skipped, not counted as gates. -/
theorem direct_focus_reachable {E : V → V → Prop} {h p c : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (parents : DominatorParents E h) (escapes : ConeEscapeTargets E h)
    (child : DominatorChild parents p c) : DirectFocusReachable parents escapes p c := by
  have propagate : ∀ w, Reach (inside E (DominatorCone E h p)) p w →
      ∀ d, DominatorChild parents p d → DominatorCone E h d w → DirectFocusReachable parents escapes p d := by
    intro w route
    induction route with
    | refl =>
      intro d hd member
      exact False.elim (child_cone_excludes_parent (strong h) parents hd member)
    | @tail a w _ edge ih =>
      intro d hd member
      by_cases fromParent : a = p
      · subst a
        have notParent : w ≠ p := fun same =>
          child_cone_excludes_parent (strong h) parents hd (same ▸ member)
        have directChild := cone_root_edge_is_child (strong h) parents edge.2.1 notParent edge.2.2
        have same := sibling_cones_disjoint (strong h) parents directChild hd
          (dominator_cone_self E h w) member
        exact ⟨d, hd, same ▸ edge.2.2, .refl⟩
      · obtain ⟨e, he, sourceIn, _⟩ := cone_child_partition vertices complete (strong h) parents edge.1 fromParent
        have reached := ih e he sourceIn
        by_cases same : e = d
        · exact same ▸ reached
        · have sourceOut : ¬ DominatorCone E h d a := by
            intro member
            exact same (sibling_cones_disjoint (strong h) parents he hd sourceIn member)
          have targetEq := cone_common_entry a w sourceOut member edge.2.2
          have actualEdge : E a d := targetEq ▸ edge.2.2
          obtain ⟨f, hf, sourceInF, focus⟩ := child_entry_is_focus vertices complete (strong h) parents escapes
            hd fromParent sourceOut actualEdge
          have sourceEq := sibling_cones_disjoint (strong h) parents hf he sourceInF sourceIn
          have focusE : coneFocus parents escapes e = some d := sourceEq ▸ focus
          obtain ⟨start, startChild, direct, path⟩ := reached
          exact ⟨start, startChild, direct, .tail path ⟨he.1, focusE⟩⟩
  obtain ⟨xs, path⟩ := reach_has_path (strong p c)
  have confined := path_inside_common_entry cone_common_entry path (child_dominated parents child).1
  exact propagate c (walk_to_reach (path_to_walk confined)) c child (dominator_cone_self E h c)

end ReducibleFlow.Formal

