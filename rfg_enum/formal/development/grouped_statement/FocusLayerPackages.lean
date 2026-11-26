module
public import GeometryPackages

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u
variable {V : Type u}

/-- The nearest-dominator tree exists; it is not a supplied certificate. -/
theorem focus_parents_exist {E : V → V → Prop} {h : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E h) :
    Nonempty (DominatorParents E h) :=
  ⟨canonicalDominatorParents vertices complete flow⟩

/-- Canonical longest-path layers, their previous-layer predecessors, path
attainment, and uniqueness. No implementation of the depth function is part
of the statement: the rank is characterized completely by actual paths. -/
theorem focus_longest_path_layers (vertices : FiniteListing V) {E : V → V → Prop}
    (acyclic : Acyclic E) {root : V} (flow : Flow E root) :
    ∃ rank : V → Nat, rank root = 0 ∧ (∀ a b, E a b → rank a < rank b) ∧
      (∀ v, v ≠ root → ∃ u, E u v ∧ rank v = rank u + 1) ∧
      (∀ v, (∀ xs, Path E root xs v → xs.length ≤ rank v) ∧
        ∃ xs, Path E root xs v ∧ xs.length = rank v) ∧
      ∀ other : V → Nat, (∀ v xs, Path E root xs v → xs.length ≤ other v) →
        (∀ v, ∃ xs, Path E root xs v ∧ xs.length = other v) → other = rank := by
  have layers := dag_longest_path_layers vertices acyclic flow
  refine ⟨DAGDepth vertices acyclic, layers.1, layers.2.1, layers.2.2.1, layers.2.2.2, ?_⟩
  intro other bounds attained
  exact dag_longest_path_rank_unique vertices acyclic flow other bounds attained

end ReducibleFlow.Statement
