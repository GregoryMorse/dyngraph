module
public import RegionCountFormula

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def NoConeSingletonPredecessor (E : V → V → Prop) (cones : V → Prop) : Prop :=
  ∀ i, cones i → ∀ v, ¬ (E i v ∧ ∀ u, E u v → u = i)

def ConeAvoidCoverage (E : V → V → Prop) (root : V) (cones : V → Prop) : Prop :=
  Flow E root ∧ ∀ i, cones i → ∀ v, v ≠ i → Reach (deleteVertex E i) root v

theorem cone_coverage_no_single_predecessor {E : V → V → Prop} {root : V}
    {cones : V → Prop} (acyclic : Acyclic E)
    (coverage : ConeAvoidCoverage E root cones) : NoConeSingletonPredecessor E cones := by
  intro i cone v ⟨edge, only⟩
  have rootDifferent : root ≠ v := by
    intro same
    subst v
    exact acyclic i root edge (coverage.1 i)
  have proper : v ≠ i := by
    intro same
    subst v
    exact acyclic i i edge Reach.refl
  obtain ⟨xs, walk⟩ := reach_has_walk (coverage.2 i cone v proper)
  have nonempty : xs ≠ [] := by
    intro empty
    subst xs
    cases walk
    exact rootDifferent rfl
  obtain ⟨u, _, last⟩ := walk_last_edge walk nonempty
  exact last.1 (only u last.2.2)

theorem no_single_cone_predecessor_coverage {E : V → V → Prop} {root : V}
    {cones : V → Prop} (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (acyclic : Acyclic E) (flow : Flow E root)
    (noSingle : NoConeSingletonPredecessor E cones) : ConeAvoidCoverage E root cones := by
  refine ⟨flow, ?_⟩
  intro i cone
  intro target
  apply (finite_acyclic_wellFounded vertices complete acyclic).induction target
  intro v ih proper
  by_cases atRoot : v = root
  · subst v
    exact Reach.refl
  · obtain ⟨xs, walk⟩ := reach_has_walk (flow v)
    have nonempty : xs ≠ [] := by
      intro empty
      subst xs
      cases walk
      exact atRoot rfl
    obtain ⟨u, _, edge⟩ := walk_last_edge walk nonempty
    have incoming : ∃ a, a ≠ i ∧ E a v := by
      classical
      by_cases existsOther : ∃ a, a ≠ i ∧ E a v
      · exact existsOther
      · have only : ∀ a, E a v → a = i := by
          intro a av
          exact Classical.byContradiction (fun different => existsOther ⟨a, different, av⟩)
        have selectedEdge : E i v := only u edge ▸ edge
        exact False.elim (noSingle i cone v ⟨selectedEdge, only⟩)
    obtain ⟨a, aProper, av⟩ := incoming
    exact Reach.tail (ih a av aProper) ⟨aProper, proper, av⟩

/-- The exact single-deletion coverage criterion used by the layered
assembly evaluator. Deleted cone vertices themselves are not targets. -/
theorem dag_cone_coverage_iff {E : V → V → Prop} {root : V} {cones : V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (acyclic : Acyclic E) :
    ConeAvoidCoverage E root cones ↔ Flow E root ∧ NoConeSingletonPredecessor E cones :=
  ⟨fun coverage => ⟨coverage.1, cone_coverage_no_single_predecessor acyclic coverage⟩,
    fun ⟨flow, noSingle⟩ => no_single_cone_predecessor_coverage vertices complete acyclic flow noSingle⟩

end ReducibleFlow.Formal

