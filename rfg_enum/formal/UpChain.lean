module
public import FlatGrammarBijection

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def AllUpTreeChain {h : V} (tree : RootedParentTree V h) (focus : V → Option V) (v : V) : Prop :=
  ∀ p, TreeCone tree p v → p ≠ h → focus p = none

theorem resolved_focus_h_iff_up_chain {h : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (focus : V → Option V)
    (siblings : SiblingFocus tree focus) (resolved : ResolvedTreeFocus tree focus) (v : V) :
    resolved.target v = h ↔ AllUpTreeChain tree focus v := by
  apply (tree_wellFounded tree vertices complete).induction v
  intro x ih
  by_cases root : x = h
  · subst x
    constructor
    · intro _ p member different
      exact False.elim (different (tree_cone_root_only tree member))
    · exact fun _ => resolved.root
  · cases focused : focus x with
    | some y =>
      have notRoot := (siblings x y root focused).1.1
      constructor
      · intro targetEq
        exact False.elim (notRoot ((resolved.some x y root focused).symm.trans targetEq))
      · intro chain
        have up := chain x .refl root
        rw [focused] at up
        cases up
    | none =>
      have parentEquivalence := ih (tree.parent x) ⟨root, rfl⟩
      constructor
      · intro targetEq
        have parentEq := (resolved.up x root focused).symm.trans targetEq
        have parentChain := parentEquivalence.mp parentEq
        intro p member different
        by_cases same : p = x
        · subst p
          exact focused
        · exact parentChain p (tree_cone_parent tree member (Ne.symm same)) different
      · intro chain
        apply (resolved.up x root focused).trans
        apply parentEquivalence.mpr
        intro p member different
        exact chain p (reach_trans member (reach_edge ⟨root, rfl⟩)) different

theorem resolved_ancestor_targets_h_iff_up_chain {h : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (focus : V → Option V)
    (siblings : SiblingFocus tree focus) (resolved : ResolvedTreeFocus tree focus) (v : V) :
    (∀ p, TreeCone tree p v → p ≠ h → resolved.target p = h) ↔ AllUpTreeChain tree focus v := by
  constructor
  · intro targets p member different
    exact (resolved_focus_h_iff_up_chain tree vertices complete focus siblings resolved p).mp
      (targets p member different) p .refl different
  · intro chain p member _
    apply (resolved_focus_h_iff_up_chain tree vertices complete focus siblings resolved p).mpr
    intro a ancestor different
    exact chain a (reach_trans ancestor member) different

end ReducibleFlow.Formal

