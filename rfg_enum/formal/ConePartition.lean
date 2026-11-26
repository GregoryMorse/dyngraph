module
public import DominatorTree

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def DominatorChild {E : V → V → Prop} {h : V} (parents : DominatorParents E h) (p c : V) : Prop :=
  c ≠ h ∧ parents.parent c = p

theorem child_dominated {E : V → V → Prop} {h p c : V} (parents : DominatorParents E h)
    (child : DominatorChild parents p c) : StrictDominates E h p c := by
  simpa only [child.2] using parents.strict c child.1

theorem distinct_children_incomparable {E : V → V → Prop} {h p c d : V}
    (flow : Flow E h) (parents : DominatorParents E h)
    (first : DominatorChild parents p c) (second : DominatorChild parents p d) (different : c ≠ d) :
    ¬ Dominates E h c d := by
  intro dom
  have above := parents.nearest d second.1 c different dom
  rw [second.2] at above
  have below := child_dominated parents first
  exact below.2 (dominates_antisymm (flow c) below.1 above)

theorem sibling_cones_disjoint {E : V → V → Prop} {h p c d v : V}
    (flow : Flow E h) (parents : DominatorParents E h)
    (first : DominatorChild parents p c) (second : DominatorChild parents p d)
    (left : DominatorCone E h c v) (right : DominatorCone E h d v) : c = d := by
  classical
  by_cases same : c = d
  · exact same
  · rcases dominators_chain (flow v) left right with before | after
    · exact False.elim (distinct_children_incomparable flow parents first second same before)
    · exact False.elim (distinct_children_incomparable flow parents second first (Ne.symm same) after)

/-- Each non-root vertex of a cone lies in exactly one child cone.
This is the recursive partition of the grammar, derived from domination. -/
theorem cone_child_partition {E : V → V → Prop} {h p v : V}
    (vertices : List V) (complete : ∀ w, w ∈ vertices)
    (flow : Flow E h) (parents : DominatorParents E h)
    (inside : DominatorCone E h p v) (different : v ≠ p) :
    ∃ c, DominatorChild parents p c ∧ DominatorCone E h c v ∧
      ∀ d, DominatorChild parents p d → DominatorCone E h d v → d = c := by
  obtain ⟨xs, path⟩ := reach_has_path ((dominates_iff_parent_reach vertices complete flow parents).mp inside)
  cases path with
  | nil => exact False.elim (different rfl)
  | @cons _ c _ ys edge tail _ =>
    have child : DominatorChild parents p c := ⟨edge.1, edge.2.symm⟩
    have member := parent_reach_dominates parents (walk_to_reach (path_to_walk tail))
    exact ⟨c, child, member, fun d hd hv => sibling_cones_disjoint flow parents hd child hv member⟩

theorem child_cone_subset {E : V → V → Prop} {h p c v : V} (parents : DominatorParents E h)
    (child : DominatorChild parents p c) (member : DominatorCone E h c v) :
    DominatorCone E h p v := dominates_trans (child_dominated parents child).1 member

theorem child_cone_excludes_parent {E : V → V → Prop} {h p c : V}
    (flow : Flow E h) (parents : DominatorParents E h) (child : DominatorChild parents p c) :
    ¬ DominatorCone E h c p := by
  intro member
  have strict := child_dominated parents child
  exact strict.2 (dominates_antisymm (flow c) strict.1 member)

theorem root_cone_partition {E : V → V → Prop} {h v : V}
    (vertices : List V) (complete : ∀ w, w ∈ vertices)
    (flow : Flow E h) (parents : DominatorParents E h) (different : v ≠ h) :
    ∃ c, DominatorChild parents h c ∧ DominatorCone E h c v ∧
      ∀ d, DominatorChild parents h d → DominatorCone E h d v → d = c :=
  cone_child_partition vertices complete flow parents (dominates_root E h v) different

/-- An original graph edge from a cone root into its proper descendants
can target only an immediate child root, not a deeper vertex. -/
theorem cone_root_edge_is_child {E : V → V → Prop} {h p v : V}
    (flow : Flow E h) (parents : DominatorParents E h)
    (member : DominatorCone E h p v) (different : v ≠ p) (edge : E p v) :
    DominatorChild parents p v := by
  have notRoot : v ≠ h := by
    intro same
    subst v
    exact different (dominates_antisymm (flow p) (dominates_root E h p) member)
  have strict := parents.strict v notRoot
  have parentBelow := parents.nearest v notRoot p (Ne.symm different) member
  have parentAbove : Dominates E h (parents.parent v) p := by
    by_cases same : parents.parent v = p
    · subst p
      exact dominates_self E h (parents.parent v)
    · exact dominates_of_avoiding_suffix strict.1 (Ne.symm strict.2)
        (reach_edge ⟨Ne.symm same, Ne.symm strict.2, edge⟩)
  exact ⟨notRoot, (dominates_antisymm (flow (parents.parent v)) parentBelow parentAbove).symm⟩

end ReducibleFlow.Formal

