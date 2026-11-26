module
public import FocusResolution

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def GrammarFocusArc {h : V} (focus : V → Option V) (a b : V) : Prop :=
  a ≠ h ∧ focus a = some b

theorem sibling_focus_reach_level {h p a b : V} (tree : RootedParentTree V h)
    (focus : V → Option V) (siblings : SiblingFocus tree focus)
    (child : TreeChild tree p a) (path : Reach (GrammarFocusArc (h := h) focus) a b) :
    TreeChild tree p b ∧
      Reach (inside (GrammarFocusArc (h := h) focus) (TreeChild tree p)) a b := by
  induction path with
  | refl => exact ⟨child, .refl⟩
  | @tail x y _ edge ih =>
    have nextChild : TreeChild tree p y := by
      simpa only [ih.1.2] using (siblings x y edge.1 edge.2).1
    exact ⟨nextChild, .tail ih.2 ⟨ih.1, nextChild, edge⟩⟩

/-- Global focus acyclicity is exactly the manuscript's acyclicity at
each sibling level, since a focus path never changes its assembly. -/
theorem sibling_focus_acyclic_iff {h : V} (tree : RootedParentTree V h)
    (focus : V → Option V) (siblings : SiblingFocus tree focus) :
    Acyclic (GrammarFocusArc (h := h) focus) ↔
      ∀ p, Acyclic (inside (GrammarFocusArc (h := h) focus) (TreeChild tree p)) := by
  constructor
  · intro acyclic p a b edge back
    exact acyclic a b edge.2.2 (reach_mono (fun _ _ e => e.2.2) back)
  · intro levels a b edge back
    have aChild : TreeChild tree (tree.parent a) a := ⟨edge.1, rfl⟩
    have bChild := (siblings a b edge.1 edge.2).1
    exact levels (tree.parent a) a b ⟨aChild, bChild, edge⟩
      (sibling_focus_reach_level tree focus siblings bChild back).2

/-- Independent data in the cone-focus grammar. The fields are exactly
tree, sibling foci, direct-set bits, and escape bits, with their local
combinatorial constraints. There is no assumed graph validity. -/
structure FlatGrammarData (V : Type u) (h : V) where
  tree : RootedParentTree V h
  focus : V → Option V
  rootFocus : focus h = none
  siblings : SiblingFocus tree focus
  acyclicFocus : Acyclic (GrammarFocusArc (h := h) focus)
  direct : V → Prop
  rootDirect : ¬ direct h
  directOrTwo : ∀ p c, TreeChild tree p c → direct c ∨
    ∃ d e, TreeChild tree p d ∧ TreeChild tree p e ∧ d ≠ e ∧
      focus d = some c ∧ focus e = some c
  directReach : ∀ p c, TreeChild tree p c →
    ∃ d, TreeChild tree p d ∧ direct d ∧ Reach (GrammarFocusArc (h := h) focus) d c
  escape : V → Prop
  rootEscape : ¬ escape h
  childlessEscape : ∀ x, x ≠ h → (∀ c, ¬ TreeChild tree x c) → escape x

def grammarRelation {h : V} (data : FlatGrammarData V h)
    (resolved : ResolvedTreeFocus data.tree data.focus) (a b : V) : Prop :=
  (TreeChild data.tree a b ∧ data.direct b) ∨
    (a ≠ h ∧ data.escape a ∧ b = resolved.target a)

theorem grammar_loopless {h x : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) :
    ¬ grammarRelation data resolved x x := by
  intro edge
  rcases edge with ⟨child, _⟩ | ⟨different, _, same⟩
  · exact tree_parent_ne data.tree child.1 child.2
  · exact resolved_focus_outside_cone data.tree vertices complete data.focus data.siblings resolved x different
      (same ▸ (show TreeCone data.tree x x from .refl))

theorem grammar_cone_entry {h p a b : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus)
    (outside : ¬ TreeCone data.tree p a) (inside : TreeCone data.tree p b)
    (edge : grammarRelation data resolved a b) : b = p := by
  rcases edge with ⟨child, _⟩ | ⟨_, _, target⟩
  · by_cases same : b = p
    · exact same
    · have parentInside := tree_cone_parent data.tree inside same
      rw [child.2] at parentInside
      exact False.elim (outside parentInside)
  · rw [target] at inside ⊢
    exact resolved_focus_entry data.tree vertices complete data.focus data.siblings resolved outside inside

theorem grammar_cone_exit {h p a b : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus)
    (inside : TreeCone data.tree p a) (outside : ¬ TreeCone data.tree p b)
    (edge : grammarRelation data resolved a b) : b = resolved.target p := by
  rcases edge with ⟨child, _⟩ | ⟨_, _, target⟩
  · exact False.elim (outside (reach_trans inside (reach_edge ⟨child.1, child.2.symm⟩)))
  · rw [target] at outside ⊢
    exact resolved_focus_exit data.tree vertices complete data.focus data.siblings resolved inside outside

theorem grammar_tree_cones_dominate {h p v : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ w, w ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) (member : TreeCone data.tree p v) :
    Dominates (grammarRelation data resolved) h p v := by
  by_cases root : p = h
  · subst p
    exact dominates_root _ _ _
  · exact common_entry_dominates
      (fun _ _ outside inside edge => grammar_cone_entry data vertices complete resolved outside inside edge)
      (fun inside => root (tree_cone_root_only data.tree inside)) member

end ReducibleFlow.Formal

