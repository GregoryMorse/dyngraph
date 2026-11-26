module
public import RootedTree

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- The two resolution equations, with no graph-theoretic premises. -/
structure ResolvedTreeFocus {h : V} (tree : RootedParentTree V h) (focus : V → Option V) where
  target : V → V
  root : target h = h
  some : ∀ x y, x ≠ h → focus x = some y → target x = y
  up : ∀ x, x ≠ h → focus x = none → target x = target (tree.parent x)

noncomputable def treeFocusStep {h : V} (tree : RootedParentTree V h)
    (focus : V → Option V) (x : V) (previous : ∀ p, TreeArc tree p x → V) : V := by
  classical
  exact if different : x ≠ h then
    match focus x with
    | some y => y
    | none => previous (tree.parent x) ⟨different, rfl⟩
  else h

/-- UP resolution is a genuine terminating construction from the parent
tree and focus labels. It does not introduce independent target choices. -/
noncomputable def resolveTreeFocus {h : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (focus : V → Option V) :
    ResolvedTreeFocus tree focus := by
  classical
  let wf := tree_wellFounded tree vertices complete
  let target := wf.fix (treeFocusStep tree focus)
  have equation : ∀ x, target x = treeFocusStep tree focus x (fun p _ => target p) :=
    fun x => wf.fix_eq (treeFocusStep tree focus) x
  refine { target := target, root := ?_, some := ?_, up := ?_ }
  · rw [equation h]
    simp [treeFocusStep]
  · intro x y different focused
    rw [equation x]
    simp only [treeFocusStep, dif_pos different, focused]
  · intro x different focused
    rw [equation x]
    simp only [treeFocusStep, dif_pos different, focused]

theorem resolved_tree_focus_unique {h : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (focus : V → Option V)
    (first second : ResolvedTreeFocus tree focus) : first.target = second.target := by
  funext x
  apply (tree_wellFounded tree vertices complete).induction x
  intro v ih
  by_cases root : v = h
  · subst v
    exact first.root.trans second.root.symm
  · cases focused : focus v with
    | some y => exact (first.some v y root focused).trans (second.some v y root focused).symm
    | none =>
      rw [first.up v root focused, second.up v root focused]
      exact ih (tree.parent v) ⟨root, rfl⟩

/-- Valid ordinary foci point to different siblings. -/
def SiblingFocus {h : V} (tree : RootedParentTree V h) (focus : V → Option V) : Prop :=
  ∀ x y, x ≠ h → focus x = some y → TreeChild tree (tree.parent x) y ∧ y ≠ x

theorem resolved_focus_outside_cone {h : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (focus : V → Option V)
    (siblings : SiblingFocus tree focus) (resolved : ResolvedTreeFocus tree focus)
    (x : V) (different : x ≠ h) : ¬ TreeCone tree x (resolved.target x) := by
  have result : ∀ v, v ≠ h → ¬ TreeCone tree v (resolved.target v) := by
    intro v
    apply (tree_wellFounded tree vertices complete).induction v
    intro a ih notRoot inside
    cases focused : focus a with
    | some y =>
      have child := siblings a y notRoot focused
      have inSibling : TreeCone tree y (resolved.target a) := by
        rw [resolved.some a y notRoot focused]
        exact .refl
      exact child.2 (tree_sibling_cones_disjoint tree child.1 ⟨notRoot, rfl⟩ inSibling inside)
    | none =>
      rw [resolved.up a notRoot focused] at inside
      have parentInside := tree_child_cone_subset tree ⟨notRoot, rfl⟩ inside
      by_cases parentRoot : tree.parent a = h
      · rw [parentRoot, resolved.root] at inside
        exact notRoot (tree_cone_root_only tree inside)
      · exact ih (tree.parent a) ⟨notRoot, rfl⟩ parentRoot parentInside
  exact result x different

/-- A resolved target cannot enter a prescribed cone below its root. -/
theorem resolved_focus_entry {h p a : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (focus : V → Option V)
    (siblings : SiblingFocus tree focus) (resolved : ResolvedTreeFocus tree focus)
    (outside : ¬ TreeCone tree p a) (inside : TreeCone tree p (resolved.target a)) :
    resolved.target a = p := by
  have result : ∀ v, ¬ TreeCone tree p v → TreeCone tree p (resolved.target v) →
      resolved.target v = p := by
    intro v
    apply (tree_wellFounded tree vertices complete).induction v
    intro x ih out inn
    by_cases root : x = h
    · subst x
      rw [resolved.root] at inn ⊢
      exact (tree_cone_root_only tree inn).symm
    · cases focused : focus x with
      | some y =>
        rw [resolved.some x y root focused] at inn ⊢
        by_cases same : y = p
        · exact same
        · have child := (siblings x y root focused).1
          have ancestor := tree_cone_parent tree inn same
          rw [child.2] at ancestor
          exact False.elim (out (reach_trans ancestor (reach_edge ⟨root, rfl⟩)))
      | none =>
        rw [resolved.up x root focused] at inn ⊢
        have outParent : ¬ TreeCone tree p (tree.parent x) := by
          intro ancestor
          exact out (reach_trans ancestor (reach_edge ⟨root, rfl⟩))
        exact ih (tree.parent x) ⟨root, rfl⟩ outParent inn
  exact result a outside inside

/-- Leaving any ancestor cone uses that cone's resolved target. -/
theorem resolved_focus_exit {h p a : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (focus : V → Option V)
    (siblings : SiblingFocus tree focus) (resolved : ResolvedTreeFocus tree focus)
    (inside : TreeCone tree p a) (outside : ¬ TreeCone tree p (resolved.target a)) :
    resolved.target a = resolved.target p := by
  have result : ∀ v, TreeCone tree p v → ¬ TreeCone tree p (resolved.target v) →
      resolved.target v = resolved.target p := by
    intro v
    apply (tree_wellFounded tree vertices complete).induction v
    intro x ih inn out
    by_cases same : x = p
    · subst x
      rfl
    · have ancestor := tree_cone_parent tree inn same
      have notRoot : x ≠ h := by
        intro eq
        subst x
        exact same (tree_cone_root_only tree inn).symm
      cases focused : focus x with
      | some y =>
        have child := (siblings x y notRoot focused).1
        have targetInside : TreeCone tree p y :=
          reach_trans ancestor (reach_edge ⟨child.1, child.2.symm⟩)
        exact False.elim (out ((resolved.some x y notRoot focused).symm ▸ targetInside))
      | none =>
        rw [resolved.up x notRoot focused] at out ⊢
        exact ih (tree.parent x) ⟨notRoot, rfl⟩ ancestor out
  exact result a inside outside

theorem resolved_focus_ne_ancestor {h p a : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (focus : V → Option V)
    (siblings : SiblingFocus tree focus) (resolved : ResolvedTreeFocus tree focus)
    (notRoot : p ≠ h) (inside : TreeCone tree p a) : resolved.target a ≠ p := by
  have result : ∀ v, TreeCone tree p v → resolved.target v ≠ p := by
    intro v
    apply (tree_wellFounded tree vertices complete).induction v
    intro x ih inn same
    by_cases rootSame : x = p
    · subst x
      exact resolved_focus_outside_cone tree vertices complete focus siblings resolved p notRoot
        (same.symm ▸ (show TreeCone tree p p from .refl))
    · have ancestor := tree_cone_parent tree inn rootSame
      have xNe : x ≠ h := by
        intro eq
        subst x
        exact notRoot (tree_cone_root_only tree inn)
      cases focused : focus x with
      | some y =>
        have child := (siblings x y xNe focused).1
        have yEq := (resolved.some x y xNe focused).symm.trans same
        have impossible := tree_child_cone_excludes_parent tree child
        apply impossible
        rw [yEq]
        exact ancestor
      | none =>
        rw [resolved.up x xNe focused] at same
        exact ih (tree.parent x) ⟨xNe, rfl⟩ ancestor same
  exact result a inside

end ReducibleFlow.Formal

