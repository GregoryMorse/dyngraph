module
public import GrammarFlatness

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem grammar_focus_path_avoiding {h z d c : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus)
    (focused : GrammarFocusArc (h := h) data.focus d c)
    (outside : ¬ TreeCone data.tree d z) (targetNe : c ≠ z) :
    Reach (deleteVertex (grammarRelation data resolved) z) d c := by
  have targetEq := resolved.some d c focused.1 focused.2
  have sourceNe : ∀ a, TreeCone data.tree d a → a ≠ z := by
    intro a member same
    exact outside (same ▸ member)
  have lift := reach_mono (fun a b (edge : GrammarEscapeRelation data resolved d a b) =>
    show deleteVertex (grammarRelation data resolved) z a b from
    ⟨sourceNe a edge.1, by
      rcases edge.2.1 with member | target
      · exact sourceNe b member
      · exact fun same => targetNe (targetEq.symm.trans (target.symm.trans same)), edge.2.2⟩)
    (grammar_escape_path data vertices complete resolved focused.1)
  exact targetEq ▸ lift

/-- The direct-or-two-foci rule prevents an additional dominator from
appearing between a prescribed parent and child. Incoming-focus recursion
is justified by the finite acyclic focus graph. -/
theorem grammar_parent_nearest {h p c z : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus)
    (child : TreeChild data.tree p c) (different : z ≠ c)
    (dom : Dominates (grammarRelation data resolved) h z c) :
    Dominates (grammarRelation data resolved) h z p := by
  have helper : ∀ v, TreeChild data.tree p v → z ≠ v →
      Dominates (grammarRelation data resolved) h z v →
      Dominates (grammarRelation data resolved) h z p := by
    intro v
    apply (finite_acyclic_wellFounded vertices complete data.acyclicFocus).induction v
    intro x ih xChild xNe dominated
    rcases data.directOrTwo p x xChild with direct | ⟨d, e, dChild, eChild, de, dFocus, eFocus⟩
    · by_cases same : z = p
      · exact same ▸ dominates_self (grammarRelation data resolved) h z
      · exact dominates_of_avoiding_suffix dominated (Ne.symm xNe)
          (reach_edge ⟨Ne.symm same, Ne.symm xNe, Or.inl ⟨xChild, direct⟩⟩)
    · have outsidePred : ∃ q, TreeChild data.tree p q ∧ data.focus q = some x ∧
          ¬ TreeCone data.tree q z := by
        by_cases outside : ¬ TreeCone data.tree d z
        · exact ⟨d, dChild, dFocus, outside⟩
        · have inside := Classical.byContradiction outside
          exact ⟨e, eChild, eFocus, fun member => de
            (tree_sibling_cones_disjoint data.tree dChild eChild inside member)⟩
      obtain ⟨q, qChild, focused, outside⟩ := outsidePred
      have edge : GrammarFocusArc (h := h) data.focus q x := ⟨qChild.1, focused⟩
      have qNe : z ≠ q := fun same => outside
        (same.symm ▸ (show TreeCone data.tree q q from .refl))
      have qDom := dominates_of_avoiding_suffix dominated (Ne.symm xNe)
        (grammar_focus_path_avoiding data vertices complete resolved edge outside (Ne.symm xNe))
      exact ih q edge qChild qNe qDom
  exact helper c child different dom

def grammarDominatorParents {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) :
    DominatorParents (grammarRelation data resolved) h where
  parent := data.tree.parent
  root := data.tree.root
  strict := by
    intro v different
    exact ⟨grammar_tree_cones_dominate data vertices complete resolved (reach_edge ⟨different, rfl⟩),
      tree_parent_ne data.tree different⟩
  nearest := by
    intro v different a av dom
    exact grammar_parent_nearest data vertices complete resolved ⟨different, rfl⟩ av dom

theorem grammar_dominators_exact {h p v : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ w, w ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) :
    Dominates (grammarRelation data resolved) h p v ↔ TreeCone data.tree p v :=
  dominates_iff_parent_reach vertices complete (grammar_flow data vertices complete resolved)
    (grammarDominatorParents data vertices complete resolved)

theorem grammar_everywhere_valid {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) :
    ∀ root, T1T2Collapse (grammarRelation data resolved) root := by
  apply (flat_sem_iff vertices complete (grammar_strong data vertices complete resolved)
    (grammar_flat data vertices complete resolved)).mpr
  intro p notRoot a b c d aIn bOut cIn dOut first second
  have coneEq := fun x => grammar_dominators_exact data vertices complete resolved (p := p) (v := x)
  exact (grammar_cone_exit data vertices complete resolved (coneEq a |>.mp aIn)
    (fun member => bOut (coneEq b |>.mpr member)) first).trans
      (grammar_cone_exit data vertices complete resolved (coneEq c |>.mp cIn)
        (fun member => dOut (coneEq d |>.mpr member)) second).symm

/-- Full validity of reconstruction from independent grammar data. -/
theorem flat_grammar_reconstruction_valid {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) :
    Strong (grammarRelation data resolved) ∧
      Acyclic (deleteVertex (grammarRelation data resolved) h) ∧
      (∀ v, ¬ grammarRelation data resolved v v) ∧
      (∀ root, T1T2Collapse (grammarRelation data resolved) root) ∧
      (∀ p v, Dominates (grammarRelation data resolved) h p v ↔ TreeCone data.tree p v) :=
  ⟨grammar_strong data vertices complete resolved, grammar_flat data vertices complete resolved,
    fun _ => grammar_loopless data vertices complete resolved,
    grammar_everywhere_valid data vertices complete resolved,
    fun _ _ => grammar_dominators_exact data vertices complete resolved⟩

end ReducibleFlow.Formal

