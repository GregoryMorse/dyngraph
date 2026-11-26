module
public import FlatGrammar

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def GrammarEscapeRelation {h : V} (data : FlatGrammarData V h)
    (resolved : ResolvedTreeFocus data.tree data.focus) (x a b : V) : Prop :=
  TreeCone data.tree x a ∧
    (TreeCone data.tree x b ∨ b = resolved.target x) ∧ grammarRelation data resolved a b

theorem grammar_focus_sibling {h p c d : V} (data : FlatGrammarData V h)
    (child : TreeChild data.tree p c) (edge : GrammarFocusArc (h := h) data.focus c d) :
    TreeChild data.tree p d := by
  have sibling := (data.siblings c d edge.1 edge.2).1
  simpa only [child.2] using sibling

theorem grammar_up_child_exists {h p : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (nonempty : ∃ c, TreeChild data.tree p c) :
    ∃ c, TreeChild data.tree p c ∧ data.focus c = none := by
  obtain ⟨c, child, sink⟩ := finite_acyclic_source
    (S := TreeChild data.tree p) vertices complete (acyclic_reverse data.acyclicFocus) nonempty
  refine ⟨c, child, ?_⟩
  cases focused : data.focus c with
  | none => rfl
  | some d =>
    exact False.elim (sink d (grammar_focus_sibling data child ⟨child.1, focused⟩) ⟨child.1, focused⟩)

/-- Every cone is reachable from its root without leaving that cone.
Every non-root cone also has a path to its resolved target whose senders
all stay in the cone. Both conclusions are constructed simultaneously by
recursion down the prescribed tree, not assumed as grammar fields. -/
theorem grammar_cone_connectivity {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) (x : V) :
    (∀ v, TreeCone data.tree x v →
      Reach (inside (grammarRelation data resolved) (TreeCone data.tree x)) x v) ∧
    (x ≠ h → Reach (GrammarEscapeRelation data resolved x) x (resolved.target x)) := by
  let wf := finite_acyclic_wellFounded vertices complete (acyclic_reverse data.tree.acyclic)
  apply wf.induction x
  intro p ih
  have focusLift : ∀ c d, TreeChild data.tree p c →
      GrammarFocusArc (h := h) data.focus c d →
      Reach (inside (grammarRelation data resolved) (TreeCone data.tree p)) c d := by
    intro c d child focused
    have childData := ih c ⟨child.1, child.2.symm⟩
    have escapePath := childData.2 child.1
    have targetEq := resolved.some c d child.1 focused.2
    have dChild := grammar_focus_sibling data child focused
    have lift := reach_mono (fun a b (edge : GrammarEscapeRelation data resolved c a b) =>
      show inside (grammarRelation data resolved) (TreeCone data.tree p) a b from
      ⟨tree_child_cone_subset data.tree child edge.1, by
        rcases edge.2.1 with member | target
        · exact tree_child_cone_subset data.tree child member
        · rw [target, targetEq]
          exact reach_edge ⟨dChild.1, dChild.2.symm⟩,
        edge.2.2⟩) escapePath
    exact targetEq ▸ lift
  have focusWalk : ∀ d c, TreeChild data.tree p d →
      Reach (GrammarFocusArc (h := h) data.focus) d c →
      Reach (inside (grammarRelation data resolved) (TreeCone data.tree p)) d c := by
    intro d c child path
    have helper : ∀ v, Reach (GrammarFocusArc (h := h) data.focus) d v →
        TreeChild data.tree p v ∧
          Reach (inside (grammarRelation data resolved) (TreeCone data.tree p)) d v := by
      intro v walk
      induction walk with
      | refl => exact ⟨child, .refl⟩
      | @tail a b _ edge prev =>
        exact ⟨grammar_focus_sibling data prev.1 edge,
          reach_trans prev.2 (focusLift a b prev.1 edge)⟩
    exact (helper c path).2
  have reachChild : ∀ c, TreeChild data.tree p c →
      Reach (inside (grammarRelation data resolved) (TreeCone data.tree p)) p c := by
    intro c child
    obtain ⟨d, dChild, direct, path⟩ := data.directReach p c child
    exact reach_trans (reach_edge ⟨.refl, reach_edge ⟨dChild.1, dChild.2.symm⟩,
      Or.inl ⟨dChild, direct⟩⟩) (focusWalk d c dChild path)
  refine ⟨?_, ?_⟩
  · intro v member
    by_cases same : v = p
    · subst v
      exact .refl
    · obtain ⟨c, child, inChild, _⟩ := tree_cone_child_partition data.tree vertices complete member same
      have childData := ih c ⟨child.1, child.2.symm⟩
      exact reach_trans (reachChild c child) (reach_mono
        (fun _ _ edge => ⟨tree_child_cone_subset data.tree child edge.1,
          tree_child_cone_subset data.tree child edge.2.1, edge.2.2⟩)
        (childData.1 v inChild))
  · intro notRoot
    by_cases escape : data.escape p
    · exact reach_edge ⟨.refl, Or.inr rfl, Or.inr ⟨notRoot, escape, rfl⟩⟩
    · have nonempty : ∃ c, TreeChild data.tree p c := by
        apply Classical.byContradiction
        intro empty
        exact escape (data.childlessEscape p notRoot (fun c child => empty ⟨c, child⟩))
      obtain ⟨c, child, up⟩ := grammar_up_child_exists data vertices complete nonempty
      have targetEq := resolved.up c child.1 up
      have first := reach_mono (fun _ _ edge =>
        show GrammarEscapeRelation data resolved p _ _ from ⟨edge.1, Or.inl edge.2.1, edge.2.2⟩)
        (reachChild c child)
      have last := reach_mono (fun a b (edge : GrammarEscapeRelation data resolved c a b) =>
        show GrammarEscapeRelation data resolved p a b from
        ⟨tree_child_cone_subset data.tree child edge.1, by
          rcases edge.2.1 with member | target
          · exact Or.inl (tree_child_cone_subset data.tree child member)
          · exact Or.inr (target.trans (by simpa only [child.2] using targetEq)), edge.2.2⟩)
        ((ih c ⟨child.1, child.2.symm⟩).2 child.1)
      have endpointEq : resolved.target c = resolved.target p := by simpa only [child.2] using targetEq
      exact endpointEq ▸ reach_trans first last

theorem grammar_cone_flow {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) {x v : V}
    (member : TreeCone data.tree x v) :
    Reach (inside (grammarRelation data resolved) (TreeCone data.tree x)) x v :=
  (grammar_cone_connectivity data vertices complete resolved x).1 v member

theorem grammar_escape_path {h x : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) (different : x ≠ h) :
    Reach (GrammarEscapeRelation data resolved x) x (resolved.target x) :=
  (grammar_cone_connectivity data vertices complete resolved x).2 different

theorem grammar_flow {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) : Flow (grammarRelation data resolved) h := by
  intro v
  exact reach_mono (fun _ _ edge => edge.2.2)
    (grammar_cone_flow data vertices complete resolved (data.tree.flow v))

/-- Every vertex in a cone can reach that cone's resolved target. The
focus DAG guarantees termination at an UP child, including at the root. -/
theorem grammar_cone_return {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) (x : V) :
    ∀ v, TreeCone data.tree x v → Reach (grammarRelation data resolved) v (resolved.target x) := by
  let treeWF := finite_acyclic_wellFounded vertices complete (acyclic_reverse data.tree.acyclic)
  let focusWF := finite_acyclic_wellFounded vertices complete (acyclic_reverse data.acyclicFocus)
  apply treeWF.induction x
  intro p ih
  have childrenReturn : ∀ c, TreeChild data.tree p c →
      Reach (grammarRelation data resolved) c (resolved.target p) := by
    intro c
    apply focusWF.induction c
    intro d next child
    have first := ih d ⟨child.1, child.2.symm⟩ d .refl
    cases focused : data.focus d with
    | none =>
      have targetEq : resolved.target d = resolved.target p := by
        simpa only [child.2] using resolved.up d child.1 focused
      exact targetEq ▸ first
    | some e =>
      have edge : GrammarFocusArc (h := h) data.focus d e := ⟨child.1, focused⟩
      exact reach_trans ((resolved.some d e child.1 focused) ▸ first)
        (next e edge (grammar_focus_sibling data child edge))
  intro v member
  by_cases same : v = p
  · subst v
    by_cases root : p = h
    · subst p
      rw [resolved.root]
      exact .refl
    · exact reach_mono (fun _ _ edge => edge.2.2)
        (grammar_escape_path data vertices complete resolved root)
  · obtain ⟨c, child, inChild, _⟩ := tree_cone_child_partition data.tree vertices complete member same
    have first := ih c ⟨child.1, child.2.symm⟩ v inChild
    cases focused : data.focus c with
    | none =>
      have targetEq : resolved.target c = resolved.target p := by
        simpa only [child.2] using resolved.up c child.1 focused
      exact targetEq ▸ first
    | some d =>
      exact reach_trans ((resolved.some c d child.1 focused) ▸ first)
        (childrenReturn d (grammar_focus_sibling data child ⟨child.1, focused⟩))

theorem grammar_strong {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) : Strong (grammarRelation data resolved) := by
  intro a b
  have toRoot := grammar_cone_return data vertices complete resolved h a (data.tree.flow a)
  rw [resolved.root] at toRoot
  exact reach_trans toRoot (grammar_flow data vertices complete resolved b)

end ReducibleFlow.Formal

