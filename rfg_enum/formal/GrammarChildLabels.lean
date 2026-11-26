module
public import GrammarConnectivity

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def ProperTreeCone {h : V} (tree : RootedParentTree V h) (p v : V) : Prop :=
  TreeCone tree p v ∧ v ≠ p

noncomputable def coneChildRoot {h : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (p v : V) : V := by
  classical
  exact if proper : ProperTreeCone tree p v then
    Classical.choose (tree_cone_child_partition tree vertices complete proper.1 proper.2) else p

theorem cone_child_root_spec {h p v : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ w, w ∈ vertices) (proper : ProperTreeCone tree p v) :
    TreeChild tree p (coneChildRoot tree vertices complete p v) ∧
      TreeCone tree (coneChildRoot tree vertices complete p v) v := by
  classical
  simp only [coneChildRoot, dif_pos proper]
  have spec := Classical.choose_spec (tree_cone_child_partition tree vertices complete proper.1 proper.2)
  exact ⟨spec.1, spec.2.1⟩

theorem cone_child_root_eq {h p c v : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ w, w ∈ vertices)
    (child : TreeChild tree p c) (member : TreeCone tree c v) :
    coneChildRoot tree vertices complete p v = c := by
  have proper : ProperTreeCone tree p v :=
    ⟨tree_child_cone_subset tree child member, by
      intro same
      exact tree_child_cone_excludes_parent tree child (same ▸ member)⟩
  have spec := cone_child_root_spec tree vertices complete proper
  exact tree_sibling_cones_disjoint tree spec.1 child spec.2 member

theorem grammar_no_cone_root_incoming {h p a : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) (notRoot : p ≠ h)
    (member : TreeCone data.tree p a) : ¬ grammarRelation data resolved a p := by
  intro edge
  rcases edge with ⟨child, _⟩ | ⟨_, _, target⟩
  · exact tree_child_cone_excludes_parent data.tree child member
  · exact resolved_focus_ne_ancestor data.tree vertices complete data.focus data.siblings resolved
      notRoot member target.symm

/-- Internal edges between different child cones are precisely ordinary
focus steps at this sibling level. This statement is independent of the
eventual dominator identity of the constructed graph. -/
theorem grammar_proper_edge_labels {h p a b : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus)
    (edge : inside (grammarRelation data resolved) (ProperTreeCone data.tree p) a b) :
    coneChildRoot data.tree vertices complete p a = coneChildRoot data.tree vertices complete p b ∨
      GrammarFocusArc (h := h) data.focus (coneChildRoot data.tree vertices complete p a)
        (coneChildRoot data.tree vertices complete p b) := by
  classical
  let c := coneChildRoot data.tree vertices complete p a
  let d := coneChildRoot data.tree vertices complete p b
  have aSpec := cone_child_root_spec data.tree vertices complete edge.1
  have bSpec := cone_child_root_spec data.tree vertices complete edge.2.1
  have cChild : TreeChild data.tree p c := aSpec.1
  have dChild : TreeChild data.tree p d := bSpec.1
  by_cases same : c = d
  · exact Or.inl same
  · apply Or.inr
    rcases edge.2.2 with ⟨child, _⟩ | ⟨aNe, escapeBit, target⟩
    · have bInC : TreeCone data.tree c b :=
        reach_trans aSpec.2 (reach_edge ⟨child.1, child.2.symm⟩)
      exact False.elim (same (tree_sibling_cones_disjoint data.tree aSpec.1 bSpec.1 bInC bSpec.2))
    · have outsideC : ¬ TreeCone data.tree c b := by
        intro inside
        exact same (tree_sibling_cones_disjoint data.tree aSpec.1 bSpec.1 inside bSpec.2)
      have resolvedEq : b = resolved.target c :=
        grammar_cone_exit data vertices complete resolved aSpec.2 outsideC (Or.inr ⟨aNe, escapeBit, target⟩)
      cases focused : data.focus c with
      | none =>
        have targetEq : b = resolved.target p := by
          have up := resolved.up c cChild.1 focused
          simpa only [cChild.2] using resolvedEq.trans up
        by_cases root : p = h
        · subst p
          exact False.elim (edge.2.1.2 (targetEq.trans resolved.root))
        · exact False.elim (resolved_focus_outside_cone data.tree vertices complete data.focus
            data.siblings resolved p root (targetEq ▸ edge.2.1.1))
      | some y =>
        have sibling := (data.siblings c y cChild.1 focused).1
        have yChild : TreeChild data.tree p y := by simpa only [cChild.2] using sibling
        have bEq : b = y := resolvedEq.trans (resolved.some c y cChild.1 focused)
        have yEq : y = d := tree_sibling_cones_disjoint data.tree yChild bSpec.1
          (bEq.symm ▸ (show TreeCone data.tree y y from .refl)) bSpec.2
        change c ≠ h ∧ data.focus c = some d
        exact ⟨cChild.1, by rw [← yEq]; exact focused⟩

end ReducibleFlow.Formal

