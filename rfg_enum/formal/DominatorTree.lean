module
public import FlatSEM

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem dominates_antisymm {E : V → V → Prop} {h a b : V}
    (reachable : Reach E h b) (first : Dominates E h a b) (second : Dominates E h b a) :
    a = b := by
  classical
  by_cases same : a = b
  · exact same
  obtain ⟨xs, path⟩ := reach_has_path reachable
  obtain ⟨ps, qs, prefixPath, _, split, _⟩ := path_split path
    (dominates_iff_paths.mp first xs path)
  have absent : b ∉ ps ++ [a] := by
    intro member
    rcases (show b ∈ ps ∨ b = a by simpa using member) with member | eq
    · exact path_end_not_mem path (by rw [split]; exact List.mem_append_left qs member)
    · exact same eq.symm
  exact False.elim (absent (dominates_iff_paths.mp second ps prefixPath))

def StrictDominates (E : V → V → Prop) (h a b : V) : Prop :=
  Dominates E h a b ∧ a ≠ b

theorem strict_dominator_reach {E : V → V → Prop} {h a b : V}
    (path : Reach (StrictDominates E h) a b) : Dominates E h a b := by
  induction path with
  | refl => exact dominates_self E h a
  | tail _ edge ih => exact dominates_trans ih edge.1

theorem strict_dominates_acyclic {E : V → V → Prop} {h : V}
    (flow : Flow E h) : Acyclic (StrictDominates E h) := by
  intro a b edge back
  exact edge.2 (dominates_antisymm (flow b) edge.1 (strict_dominator_reach back))

theorem acyclic_reverse {E : V → V → Prop} (acyclic : Acyclic E) :
    Acyclic (fun a b => E b a) := by
  intro a b edge back
  exact acyclic b a edge (reach_reverse back)

/-- The nearest strict dominator exists without assuming a dominator
tree. Finiteness supplies a source in the reversed strict-dominance order;
the independently proved chain property makes it nearest and unique. -/
theorem immediate_dominator_exists {E : V → V → Prop} {h v : V}
    (vertices : List V) (complete : ∀ w, w ∈ vertices) (flow : Flow E h) (different : v ≠ h) :
    ∃ p, StrictDominates E h p v ∧
      ∀ a, a ≠ v → Dominates E h a v → Dominates E h a p := by
  obtain ⟨p, member, source⟩ := finite_acyclic_source (S := fun p => StrictDominates E h p v)
    vertices complete
    (acyclic_reverse (strict_dominates_acyclic flow))
    ⟨h, dominates_root E h v, Ne.symm different⟩
  refine ⟨p, member, ?_⟩
  intro a av dom
  rcases dominators_chain (flow v) dom member.1 with before | after
  · exact before
  · by_cases same : a = p
    · subst a
      exact dominates_self E h p
    · exact False.elim (source a ⟨dom, av⟩ ⟨after, Ne.symm same⟩)

structure DominatorParents (E : V → V → Prop) (h : V) where
  parent : V → V
  root : parent h = h
  strict : ∀ v, v ≠ h → StrictDominates E h (parent v) v
  nearest : ∀ v, v ≠ h → ∀ a, a ≠ v → Dominates E h a v → Dominates E h a (parent v)

noncomputable def canonicalDominatorParents {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ w, w ∈ vertices) (flow : Flow E h) :
    DominatorParents E h := by
  classical
  let parent : V → V := fun v => if different : v ≠ h then
    Classical.choose (immediate_dominator_exists vertices complete flow different) else h
  refine { parent := parent, root := ?_, strict := ?_, nearest := ?_ }
  · simp [parent]
  · intro v different
    simp only [parent, dif_pos different]
    exact (Classical.choose_spec (immediate_dominator_exists vertices complete flow different)).1
  · intro v different a av dom
    simp only [parent, dif_pos different]
    exact (Classical.choose_spec (immediate_dominator_exists vertices complete flow different)).2 a av dom

theorem dominator_parent_unique {E : V → V → Prop} {h : V}
    (flow : Flow E h) (first second : DominatorParents E h) : first.parent = second.parent := by
  funext v
  by_cases same : v = h
  · subst v
    exact first.root.trans second.root.symm
  · have p := first.strict v same
    have q := second.strict v same
    exact dominates_antisymm (flow (second.parent v))
      (second.nearest v same (first.parent v) p.2 p.1)
      (first.nearest v same (second.parent v) q.2 q.1)

def ParentArc {E : V → V → Prop} {h : V} (parents : DominatorParents E h) (a b : V) : Prop :=
  b ≠ h ∧ a = parents.parent b

theorem parent_arc_strict {E : V → V → Prop} {h a b : V} (parents : DominatorParents E h)
    (edge : ParentArc parents a b) : StrictDominates E h a b := by
  rw [edge.2]
  exact parents.strict b edge.1

theorem parent_arcs_acyclic {E : V → V → Prop} {h : V}
    (flow : Flow E h) (parents : DominatorParents E h) : Acyclic (ParentArc parents) := by
  intro a b edge back
  exact strict_dominates_acyclic flow a b (parent_arc_strict parents edge)
    (reach_mono (fun _ _ e => parent_arc_strict parents e) back)

theorem parent_reach_dominates {E : V → V → Prop} {h a b : V} (parents : DominatorParents E h)
    (path : Reach (ParentArc parents) a b) : Dominates E h a b :=
  strict_dominator_reach (reach_mono (fun _ _ edge => parent_arc_strict parents edge) path)

/-- Follow nearest dominators upwards. The coverage list for ancestors
shrinks strictly at every step, so no tree-existence premise is hidden. -/
theorem dominates_parent_path_bounded {E : V → V → Prop} {h : V}
    (flow : Flow E h) (parents : DominatorParents E h)
    (m : Nat) (vertices : List V) (bound : vertices.length ≤ m)
    (a v : V) (cover : ∀ w, Dominates E h w v → w ∈ vertices)
    (dom : Dominates E h a v) : Reach (ParentArc parents) a v := by
  classical
  induction m using Nat.strongRecOn generalizing vertices a v with
  | ind m ih =>
    by_cases same : a = v
    · subst v
      exact .refl
    · have notRoot : v ≠ h := by
        intro eq
        subst v
        exact same (dominates_antisymm (flow h) dom (dominates_root E h a))
      have parentSpec := parents.strict v notRoot
      have toParent := parents.nearest v notRoot a same dom
      let smaller := vertices.filter (fun w => decide (w ≠ v))
      have parentCover : ∀ w, Dominates E h w (parents.parent v) → w ∈ smaller := by
        intro w member
        have ancestor := dominates_trans member parentSpec.1
        have different : w ≠ v := by
          intro eq
          subst w
          exact parentSpec.2 (dominates_antisymm (flow v) parentSpec.1 member)
        simp only [smaller, List.mem_filter, decide_eq_true_eq]
        exact ⟨cover w ancestor, different⟩
      have le : smaller.length ≤ vertices.length := List.length_filter_le _ _
      have notEq : smaller.length ≠ vertices.length := by
        intro eq
        have every := List.length_filter_eq_length_iff.mp eq
        have impossible := every v (cover v (dominates_self E h v))
        simp at impossible
      have decrease : smaller.length < m := by omega
      have path := ih smaller.length decrease smaller (Nat.le_refl _) a
        (parents.parent v) parentCover toParent
      exact .tail path ⟨notRoot, rfl⟩

theorem dominates_iff_parent_reach {E : V → V → Prop} {h a v : V}
    (vertices : List V) (complete : ∀ w, w ∈ vertices)
    (flow : Flow E h) (parents : DominatorParents E h) :
    Dominates E h a v ↔ Reach (ParentArc parents) a v :=
  ⟨dominates_parent_path_bounded flow parents vertices.length vertices (Nat.le_refl _)
    a v (fun w _ => complete w), parent_reach_dominates parents⟩

theorem parent_tree_flow {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ w, w ∈ vertices)
    (flow : Flow E h) (parents : DominatorParents E h) : Flow (ParentArc parents) h :=
  fun v => (dominates_iff_parent_reach vertices complete flow parents).mp (dominates_root E h v)

end ReducibleFlow.Formal

