module
public import GrammarDominators
public import FlatFocus

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem rooted_parent_tree_ext {h : V} (first second : RootedParentTree V h)
    (parents : first.parent = second.parent) : first = second := by
  cases first
  cases second
  cases parents
  rfl

theorem dominator_parents_ext {E : V → V → Prop} {h : V} (first second : DominatorParents E h)
    (parents : first.parent = second.parent) : first = second := by
  cases first
  cases second
  cases parents
  rfl

theorem cone_escape_targets_ext {E : V → V → Prop} {h : V} (first second : ConeEscapeTargets E h)
    (targets : first.target = second.target) : first = second := by
  cases first
  cases second
  cases targets
  rfl

theorem flat_grammar_data_ext {h : V} (first second : FlatGrammarData V h)
    (parents : first.tree.parent = second.tree.parent) (foci : first.focus = second.focus)
    (direct : first.direct = second.direct) (escape : first.escape = second.escape) : first = second := by
  have trees := rooted_parent_tree_ext first.tree second.tree parents
  cases first
  cases second
  cases trees
  cases foci
  cases direct
  cases escape
  rfl

theorem grammar_resolution_independent {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (first second : ResolvedTreeFocus data.tree data.focus) :
    grammarRelation data first = grammarRelation data second := by
  have targets := resolved_tree_focus_unique data.tree vertices complete data.focus first second
  funext a b
  simp only [grammarRelation, targets]

def grammarConeEscapes {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) :
    ConeEscapeTargets (grammarRelation data resolved) h where
  target := resolved.target
  root := resolved.root
  outside := by
    intro x different member
    exact resolved_focus_outside_cone data.tree vertices complete data.focus data.siblings resolved x different
      ((grammar_dominators_exact data vertices complete resolved).mp member)
  carrier := by
    intro x different
    have outside := resolved_focus_outside_cone data.tree vertices complete data.focus data.siblings resolved x different
    have path := reach_mono (fun _ _ edge => edge.2.2)
      (grammar_escape_path data vertices complete resolved different)
    obtain ⟨a, b, sender, target, edge, _⟩ := first_entry
      (S := fun v => ¬ TreeCone data.tree x v) path
      (fun absent => absent .refl) outside
    have aIn : TreeCone data.tree x a := Classical.byContradiction sender
    have targetEq := grammar_cone_exit data vertices complete resolved aIn target edge
    exact ⟨a, (grammar_dominators_exact data vertices complete resolved).mpr aIn, targetEq ▸ edge⟩
  unique := by
    intro x _ a b inside outside edge
    exact grammar_cone_exit data vertices complete resolved
      ((grammar_dominators_exact data vertices complete resolved).mp inside)
      (fun member => outside ((grammar_dominators_exact data vertices complete resolved).mpr member)) edge

theorem grammar_direct_recovery {h p c : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) (child : TreeChild data.tree p c) :
    grammarRelation data resolved p c ↔ data.direct c := by
  constructor
  · intro edge
    rcases edge with ⟨_, direct⟩ | ⟨notRoot, _, target⟩
    · exact direct
    · exact False.elim (resolved_focus_outside_cone data.tree vertices complete data.focus data.siblings
        resolved p notRoot (target ▸ (reach_edge ⟨child.1, child.2.symm⟩)))
  · exact fun direct => Or.inl ⟨child, direct⟩

theorem grammar_escape_bit_recovery {h x : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) (different : x ≠ h) :
    grammarRelation data resolved x (resolved.target x) ↔ data.escape x := by
  constructor
  · intro edge
    rcases edge with ⟨child, _⟩ | ⟨_, escape, _⟩
    · exact False.elim (resolved_focus_outside_cone data.tree vertices complete data.focus data.siblings
        resolved x different (reach_edge ⟨child.1, child.2.symm⟩))
    · exact escape
  · exact fun escape => Or.inr ⟨different, escape, rfl⟩

theorem grammar_focus_recovery {h x : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) :
    coneFocus (grammarDominatorParents data vertices complete resolved)
      (grammarConeEscapes data vertices complete resolved) x = data.focus x := by
  classical
  by_cases root : x = h
  · subst x
    simp only [coneFocus, grammarConeEscapes, resolved.root, true_or, if_true, data.rootFocus]
  · cases focused : data.focus x with
    | some y =>
      apply (focus_some_iff _ _).mpr
      have child := (data.siblings x y root focused).1
      have targetEq := resolved.some x y root focused
      refine ⟨targetEq, ?_, ?_⟩
      · change resolved.target x ≠ h
        rw [targetEq]
        exact child.1
      change Dominates (grammarRelation data resolved) h (data.tree.parent x) (resolved.target x)
      rw [targetEq]
      exact (grammar_dominators_exact data vertices complete resolved).mpr
        (reach_edge ⟨child.1, child.2.symm⟩)
    | none =>
      have up := resolved.up x root focused
      have reason : resolved.target x = h ∨
          ¬ Dominates (grammarRelation data resolved) h (data.tree.parent x) (resolved.target x) := by
        by_cases parentRoot : data.tree.parent x = h
        · exact Or.inl (up.trans (by rw [parentRoot, resolved.root]))
        · apply Or.inr
          intro member
          have outside := resolved_focus_outside_cone data.tree vertices complete data.focus data.siblings
            resolved (data.tree.parent x) parentRoot
          exact outside (up ▸ ((grammar_dominators_exact data vertices complete resolved).mp member))
      exact if_pos reason

end ReducibleFlow.Formal

