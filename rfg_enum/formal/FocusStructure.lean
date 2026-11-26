module
public import FocusOrbit

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Intersecting dominator cones are nested, on every flow graph. -/
theorem dominator_cones_laminar {E : V → V → Prop} {h x z v : V}
    (flow : Flow E h) (left : DominatorCone E h x v)
    (right : DominatorCone E h z v) :
    (∀ w, DominatorCone E h x w → DominatorCone E h z w) ∨
      (∀ w, DominatorCone E h z w → DominatorCone E h x w) := by
  rcases dominators_chain (flow v) left right with xBeforeZ | zBeforeX
  · exact Or.inr (fun _ member => dominates_trans xBeforeZ member)
  · exact Or.inl (fun _ member => dominates_trans zBeforeX member)

theorem flat_cone_no_shot_root {E : V → V → Prop} {h x a : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : x ≠ h)
    (member : DominatorCone E h x a) : ¬ E a x := by
  intro edge
  have sourceNe : a ≠ h := fun same =>
    dominator_cone_excludes_root different (same ▸ member)
  exact flat a x ⟨sourceNe, different, edge⟩
    (cone_reachable_avoiding_root different (strong h a) member)

theorem nested_cone_focus_target {E : V → V → Prop} {h x z a d e : V}
    (nested : ∀ w, DominatorCone E h x w → DominatorCone E h z w)
    (focus : ConeFocus E h z e) (source : DominatorCone E h x a)
    (outside : ¬ DominatorCone E h z d) (edge : E a d) : d = e :=
  focus.2.2.2 a d (nested a source) outside edge

/-- The old graph remains strongly connected when the fresh return is
removed. Thus no actual cone escape can focus on that return. -/
theorem return_vertex_not_focus {E : V → V → Prop} {h r x : V}
    (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r))) :
    ¬ ConeFocus E h x r := by
  intro focus
  by_cases same : x = r
  · subst x
    exact focus.2.1 (dominator_cone_self E h r)
  · have path := (reach_induced_iff
        (⟨x, same⟩ : {v : V // v ≠ r}) ⟨h, rootSurvives⟩).mp
        (oldStrong ⟨x, same⟩ ⟨h, rootSurvives⟩)
    obtain ⟨a, d, source, outside, edge, _⟩ := first_entry
      (S := fun v => ¬ DominatorCone E h x v) path
      (fun absent => absent (dominator_cone_self E h x))
      (dominator_cone_excludes_root focus.1)
    have member : DominatorCone E h x a := Classical.byContradiction source
    exact edge.2.1 (focus.2.2.2 a d member outside edge.2.2)

/-- In the orbit tables child roots are valid. If a vertex of such a
cone shoots the return, the return itself must lie in that cone. -/
theorem return_shot_in_valid_cone {E : V → V → Prop} {h r x a : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (different : x ≠ h) (valid : T1T2Collapse E x)
    (member : DominatorCone E h x a) (edge : E a r) :
    DominatorCone E h x r := by
  apply Classical.byContradiction
  intro outside
  obtain ⟨e, focus, _⟩ := valid_header_has_valid_focus vertices complete strong flat different valid
  have same : r = e := focus.2.2.2 a r member outside edge
  exact return_vertex_not_focus rootSurvives oldStrong (same.symm ▸ focus)

/-- The restriction applies to actual sibling cones of the dominator
tree, not to a supplied disjointness flag or a graph collision score. -/
theorem return_shooting_child_unique {E : V → V → Prop} {h r p c d a b : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (parents : DominatorParents E h)
    (first : DominatorChild parents p c) (second : DominatorChild parents p d)
    (firstValid : T1T2Collapse E c) (secondValid : T1T2Collapse E d)
    (firstMember : DominatorCone E h c a) (secondMember : DominatorCone E h d b)
    (firstShot : E a r) (secondShot : E b r) : c = d := by
  have left := return_shot_in_valid_cone vertices complete strong flat rootSurvives oldStrong
    first.1 firstValid firstMember firstShot
  have right := return_shot_in_valid_cone vertices complete strong flat rootSurvives oldStrong
    second.1 secondValid secondMember secondShot
  exact sibling_cones_disjoint (strong h) parents first second left right

/-- This stronger version also covers children of the marked orbit
closure, which need not be immediate children of the full dominator tree. -/
theorem return_shooting_cones_comparable {E : V → V → Prop} {h r c d a b : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (firstNe : c ≠ h) (secondNe : d ≠ h)
    (firstValid : T1T2Collapse E c) (secondValid : T1T2Collapse E d)
    (firstMember : DominatorCone E h c a) (secondMember : DominatorCone E h d b)
    (firstShot : E a r) (secondShot : E b r) :
    Dominates E h c d ∨ Dominates E h d c := by
  have left := return_shot_in_valid_cone vertices complete strong flat rootSurvives oldStrong
    firstNe firstValid firstMember firstShot
  have right := return_shot_in_valid_cone vertices complete strong flat rootSurvives oldStrong
    secondNe secondValid secondMember secondShot
  exact dominators_chain (strong h r) left right

end ReducibleFlow.Formal

