module
public import RankedAcyclic

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def TreeDepth {h : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) : V → Nat :=
  DAGDepth (listingFromCover vertices complete) tree.acyclic

theorem tree_depth_parent {h x : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (different : x ≠ h) :
    TreeDepth tree vertices complete x = TreeDepth tree vertices complete (tree.parent x) + 1 := by
  have edge : TreeArc tree (tree.parent x) x := ⟨different, rfl⟩
  have lower := dag_depth_edge (listingFromCover vertices complete) tree.acyclic edge
  have positive : 0 < TreeDepth tree vertices complete x := by
    change 0 < DAGDepth (listingFromCover vertices complete) tree.acyclic x
    omega
  obtain ⟨p, predecessor, depth⟩ := dag_depth_positive_predecessor
    (listingFromCover vertices complete) tree.acyclic positive
  simpa only [TreeDepth, predecessor.2] using depth

theorem resolved_target_depth {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) (x : V) :
    TreeDepth data.tree vertices complete (resolved.target x) ≤
      TreeDepth data.tree vertices complete x := by
  apply (tree_wellFounded data.tree vertices complete).induction x
  intro a ih
  by_cases root : a = h
  · subst a
    rw [resolved.root]
    exact Nat.le_refl _
  · cases focused : data.focus a with
    | some b =>
        have child := (data.siblings a b root focused).1
        rw [resolved.some a b root focused, tree_depth_parent data.tree vertices complete child.1,
          child.2, tree_depth_parent data.tree vertices complete root]
        exact Nat.le_refl _
    | none =>
        rw [resolved.up a root focused]
        have previous := ih (data.tree.parent a) ⟨root, rfl⟩
        rw [tree_depth_parent data.tree vertices complete root]
        omega

theorem resolved_target_same_depth_focus {h x : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) (different : x ≠ h)
    (equalDepth : TreeDepth data.tree vertices complete (resolved.target x) =
      TreeDepth data.tree vertices complete x) :
    GrammarFocusArc (h := h) data.focus x (resolved.target x) := by
  cases focused : data.focus x with
  | some y =>
      exact ⟨different, (resolved.some x y different focused).symm ▸ focused⟩
  | none =>
      have previous := resolved_target_depth data vertices complete resolved (data.tree.parent x)
      rw [resolved.up x different focused] at equalDepth
      have grows := tree_depth_parent data.tree vertices complete different
      omega

def FlatDependency {h : V} (data : FlatGrammarData V h)
    (resolved : ResolvedTreeFocus data.tree data.focus) (a b : V) : Prop :=
  a ≠ h ∧ (b = data.tree.parent a ∨ b = resolved.target a)

theorem flat_dependency_depth {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) {a b : V}
    (edge : FlatDependency data resolved a b) :
    TreeDepth data.tree vertices complete b ≤ TreeDepth data.tree vertices complete a := by
  rcases edge.2 with parent | target
  · rw [parent, tree_depth_parent data.tree vertices complete edge.1]
    omega
  · rw [target]
    exact resolved_target_depth data vertices complete resolved a

theorem flat_dependency_same_depth {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) {a b : V}
    (edge : FlatDependency data resolved a b)
    (same : TreeDepth data.tree vertices complete b = TreeDepth data.tree vertices complete a) :
    GrammarFocusArc (h := h) data.focus a b := by
  rcases edge.2 with parent | target
  · rw [parent, tree_depth_parent data.tree vertices complete edge.1] at same
    omega
  · subst b
    exact resolved_target_same_depth_focus data vertices complete resolved edge.1 same

theorem flat_dependency_acyclic {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) : Acyclic (FlatDependency data resolved) :=
  ranked_projection_acyclic (TreeDepth data.tree vertices complete) id
    (fun _ _ edge => flat_dependency_depth data vertices complete resolved edge)
    (fun _ _ edge same => flat_dependency_same_depth data vertices complete resolved edge same)
    data.acyclicFocus

theorem flat_dependency_corner {h x : V} (data : FlatGrammarData V h)
    (resolved : ResolvedTreeFocus data.tree data.focus) (different : x ≠ h)
    (two : data.tree.parent x ≠ resolved.target x) :
    UndirectedSupport (FlatDependency data resolved) (data.tree.parent x) (resolved.target x) := by
  refine ⟨two, ?_⟩
  cases focused : data.focus x with
  | some y =>
      have child := (data.siblings x y different focused).1
      rw [resolved.some x y different focused]
      exact Or.inr ⟨child.1, Or.inl child.2.symm⟩
  | none =>
      rw [resolved.up x different focused]
      have parentNe : data.tree.parent x ≠ h := by
        intro same
        exact two (by rw [resolved.up x different focused, same, resolved.root])
      exact Or.inl ⟨parentNe, Or.inr rfl⟩

theorem flat_dependency_scheme {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) :
    TwoEliminationScheme (FlatDependency data resolved) where
  acyclic := flat_dependency_acyclic data vertices complete resolved
  twoLater := fun a => ⟨data.tree.parent a, resolved.target a, fun _ edge => edge.2⟩
  laterClique := by
    intro a b c first second different
    rcases first.2 with parent | target <;> rcases second.2 with parentC | targetC
    · exact False.elim (different (parent.trans parentC.symm))
    · subst b; subst c
      exact flat_dependency_corner data resolved first.1 different
    · subst b; subst c
      exact support_symmetric (flat_dependency_corner data resolved first.1 (Ne.symm different))
    · exact False.elim (different (target.trans targetC.symm))

theorem flat_grammar_support_completion {h : V} (data : FlatGrammarData V h)
    (resolved : ResolvedTreeFocus data.tree data.focus) {a b : V}
    (edge : UndirectedSupport (grammarRelation data resolved) a b) :
    UndirectedSupport (FlatDependency data resolved) a b := by
  refine ⟨edge.1, ?_⟩
  have forward : ∀ x y, grammarRelation data resolved x y →
      FlatDependency data resolved x y ∨ FlatDependency data resolved y x := by
    intro x y original
    rcases original with ⟨child, _⟩ | ⟨different, _, target⟩
    · exact Or.inr ⟨child.1, Or.inl child.2.symm⟩
    · exact Or.inl ⟨different, Or.inr target⟩
  rcases edge.2 with original | reversed
  · exact forward a b original
  · exact (forward b a reversed).symm

end ReducibleFlow.Formal

