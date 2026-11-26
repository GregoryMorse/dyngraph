module
public import FlatCompletion

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- False is the input port, true the output port. The root also has
two ports: its output is the assembly apex, its input the final exit. -/
abbrev FlatPort (V : Type u) := V × Bool

def FlatPortDependency {h : V} (data : FlatGrammarData V h)
    (resolved : ResolvedTreeFocus data.tree data.focus) (a b : FlatPort V) : Prop :=
  (a.2 = true ∧ (b = (a.1, false) ∨ b = (resolved.target a.1, false))) ∨
    (a.2 = false ∧ a.1 ≠ h ∧
      (b = (data.tree.parent a.1, true) ∨ b = (resolved.target a.1, false)))

noncomputable def FlatPortRank {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (a : FlatPort V) : Nat :=
  3 * TreeDepth data.tree vertices complete a.1 + if a.2 then 2 else 1

theorem flat_port_dependency_rank {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) {a b : FlatPort V}
    (edge : FlatPortDependency data resolved a b) :
    FlatPortRank data vertices complete b ≤ FlatPortRank data vertices complete a := by
  rcases edge with ⟨output, same | target⟩ | ⟨input, different, parent | target⟩
  · subst b
    simp only [FlatPortRank, output, if_true, Bool.false_eq_true, if_false]
    omega
  · subst b
    have lower := resolved_target_depth data vertices complete resolved a.1
    simp only [FlatPortRank, output, if_true, Bool.false_eq_true, if_false]
    omega
  · subst b
    have parentDepth := tree_depth_parent data.tree vertices complete different
    simp [FlatPortRank, input]
    omega
  · subst b
    have lower := resolved_target_depth data vertices complete resolved a.1
    simp [FlatPortRank, input]
    omega

theorem flat_port_dependency_same_rank {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) {a b : FlatPort V}
    (edge : FlatPortDependency data resolved a b)
    (same : FlatPortRank data vertices complete b = FlatPortRank data vertices complete a) :
    GrammarFocusArc (h := h) data.focus a.1 b.1 := by
  rcases edge with ⟨output, source | target⟩ | ⟨input, different, parent | target⟩
  · subst b
    simp only [FlatPortRank, output, if_true, Bool.false_eq_true, if_false] at same
    omega
  · subst b
    have lower := resolved_target_depth data vertices complete resolved a.1
    simp only [FlatPortRank, output, if_true, Bool.false_eq_true, if_false] at same
    omega
  · subst b
    have parentDepth := tree_depth_parent data.tree vertices complete different
    simp [FlatPortRank, input] at same
    omega
  · subst b
    simp [FlatPortRank, input] at same
    have equalDepth : TreeDepth data.tree vertices complete (resolved.target a.1) =
        TreeDepth data.tree vertices complete a.1 := by omega
    exact resolved_target_same_depth_focus data vertices complete resolved different equalDepth

theorem flat_port_dependency_acyclic {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) :
    Acyclic (FlatPortDependency data resolved) :=
  ranked_projection_acyclic (FlatPortRank data vertices complete) Prod.fst
    (fun _ _ edge => flat_port_dependency_rank data vertices complete resolved edge)
    (fun _ _ edge same => flat_port_dependency_same_rank data vertices complete resolved edge same)
    data.acyclicFocus

theorem flat_port_input_corner {h x : V} (data : FlatGrammarData V h)
    (resolved : ResolvedTreeFocus data.tree data.focus) (different : x ≠ h) :
    UndirectedSupport (FlatPortDependency data resolved)
      (data.tree.parent x, true) (resolved.target x, false) := by
  refine ⟨by simp, ?_⟩
  cases focused : data.focus x with
  | some y =>
      have child := (data.siblings x y different focused).1
      rw [resolved.some x y different focused]
      exact Or.inr (Or.inr ⟨rfl, child.1, Or.inl (by rw [child.2])⟩)
  | none =>
      rw [resolved.up x different focused]
      exact Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)

theorem flat_port_dependency_scheme {h : V} (data : FlatGrammarData V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (resolved : ResolvedTreeFocus data.tree data.focus) :
    TwoEliminationScheme (FlatPortDependency data resolved) where
  acyclic := flat_port_dependency_acyclic data vertices complete resolved
  twoLater := by
    intro a
    by_cases output : a.2 = true
    · refine ⟨(a.1, false), (resolved.target a.1, false), ?_⟩
      intro b edge
      rcases edge with first | second
      · exact first.2
      · exact False.elim (by simpa [output] using second.1)
    · refine ⟨(data.tree.parent a.1, true), (resolved.target a.1, false), ?_⟩
      intro b edge
      rcases edge with first | second
      · exact False.elim (output first.1)
      · exact second.2.2
  laterClique := by
    intro a b c first second different
    rcases first with ⟨output, own | target⟩ | ⟨input, notRoot, parent | target⟩
    · rcases second with ⟨_, ownC | targetC⟩ | ⟨input, _, _⟩
      · exact False.elim (different (own.trans ownC.symm))
      · subst b; subst c
        have rootNe : a.1 ≠ h := by
          intro same
          exact different (by rw [same, resolved.root])
        exact ⟨different, Or.inl (Or.inr ⟨rfl, rootNe, Or.inr rfl⟩)⟩
      · exact False.elim (by simp [output] at input)
    · rcases second with ⟨_, ownC | targetC⟩ | ⟨input, _, _⟩
      · subst b; subst c
        have rootNe : a.1 ≠ h := by
          intro same
          exact different (by rw [same, resolved.root])
        exact support_symmetric ⟨Ne.symm different, Or.inl (Or.inr ⟨rfl, rootNe, Or.inr rfl⟩)⟩
      · exact False.elim (different (target.trans targetC.symm))
      · exact False.elim (by simp [output] at input)
    · rcases second with ⟨output, _⟩ | ⟨_, _, parentC | targetC⟩
      · exact False.elim (by simp [input] at output)
      · exact False.elim (different (parent.trans parentC.symm))
      · subst b; subst c
        exact flat_port_input_corner data resolved notRoot
    · rcases second with ⟨output, _⟩ | ⟨_, _, parentC | targetC⟩
      · exact False.elim (by simp [input] at output)
      · subst b; subst c
        exact support_symmetric (flat_port_input_corner data resolved notRoot)
      · exact False.elim (different (target.trans targetC.symm))

/-- The directed split-port graph has an internal edge for each atom;
all external arcs run from a source output to a destination input. -/
def FlatPortGraph {h : V} (data : FlatGrammarData V h)
    (resolved : ResolvedTreeFocus data.tree data.focus) (a b : FlatPort V) : Prop :=
  (a.2 = false ∧ b = (a.1, true)) ∨
    (a.2 = true ∧ b.2 = false ∧ grammarRelation data resolved a.1 b.1)

theorem flat_port_graph_completion {h : V} (data : FlatGrammarData V h)
    (resolved : ResolvedTreeFocus data.tree data.focus) {a b : FlatPort V}
    (edge : UndirectedSupport (FlatPortGraph data resolved) a b) :
    UndirectedSupport (FlatPortDependency data resolved) a b := by
  have original : ∀ x y, FlatPortGraph data resolved x y →
      FlatPortDependency data resolved x y ∨ FlatPortDependency data resolved y x := by
    intro x y arc
    rcases arc with ⟨input, own⟩ | ⟨output, input, ⟨child, _⟩ | ⟨notRoot, _, target⟩⟩
    · subst y
      exact Or.inr (Or.inl ⟨rfl, Or.inl (by cases x; simp_all)⟩)
    · exact Or.inr (Or.inr ⟨input, child.1, Or.inl (by cases x; simp_all [child.2])⟩)
    · exact Or.inl (Or.inl ⟨output, Or.inr (by cases y; simp_all)⟩)
  exact ⟨edge.1, edge.2.elim (original a b) (fun reversed => (original b a reversed).symm)⟩

end ReducibleFlow.Formal

