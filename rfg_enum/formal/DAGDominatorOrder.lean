module
public import AcyclicFibers
public import FlatStrongStructure
public import TwoRootTerminals

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem reachable_dominator_reaches {E : V → V → Prop} {root d target : V}
    (reachable : Reach E root target) (dom : Dominates E root d target) : Reach E d target := by
  obtain ⟨xs, path⟩ := reach_has_path reachable
  obtain ⟨_, _, _, suffix, _, _⟩ := path_split path (dominates_iff_paths.mp dom xs path)
  exact walk_to_reach (path_to_walk suffix)

theorem reach_avoids_without_suffix {E : V → V → Prop} {a b x : V}
    (reachable : Reach E a b) (noSuffix : ¬ Reach E x b) : Reach (deleteVertex E x) a b := by
  obtain ⟨xs, path⟩ := reach_has_path reachable
  have absent : x ∉ xs ++ [b] := by
    intro member
    obtain ⟨_, _, _, suffix, _, _⟩ := path_split path member
    exact noSuffix (walk_to_reach (path_to_walk suffix))
  exact walk_to_reach (walk_avoiding_vertex (path_to_walk path) absent)

theorem reach_avoids_without_prefix {E : V → V → Prop} {a b x : V}
    (reachable : Reach E a b) (noPrefix : ¬ Reach E a x) : Reach (deleteVertex E x) a b := by
  obtain ⟨xs, path⟩ := reach_has_path reachable
  have absent : x ∉ xs ++ [b] := by
    intro member
    obtain ⟨_, _, prefixPath, _, _, _⟩ := path_split path member
    exact noPrefix (walk_to_reach (path_to_walk prefixPath))
  exact walk_to_reach (walk_avoiding_vertex (path_to_walk path) absent)

theorem dag_two_ordered_predecessors_impossible {E : V → V → Prop} {b z p q v : V}
    (acyclic : Acyclic E) (toP : Reach E b p) (toQ : Reach E b q) (toZ : Reach E v z)
    (pEdge : E p v) (qEdge : E q v) (different : p ≠ q)
    (before : Dominates E b p q) (dominatesSink : Dominates E b q z) : False := by
  have pToQ := reachable_dominator_reaches toQ before
  have noQP : ¬ Reach E q p := fun back => different (acyclic_reach_antisymm acyclic pToQ back)
  have noVQ : ¬ Reach E v q := fun back => acyclic q v qEdge back
  have prefixPath := reach_avoids_without_suffix toP noQP
  have suffix := reach_avoids_without_prefix toZ noVQ
  have vNe : v ≠ q := fun same => acyclic_no_loop acyclic (same ▸ qEdge)
  have avoiding := reach_trans (.tail prefixPath ⟨different, vNe, pEdge⟩) suffix
  rcases dominatesSink with atRoot | atSink | absent
  · exact noQP (atRoot.symm ▸ toP)
  · exact noVQ (atSink.symm ▸ toZ)
  · exact absent avoiding

/-- Two distinct incoming neighbours cannot both dominate the common
sink. Dominator comparability and DAG acyclicity prohibit the bypass. -/
theorem dag_sink_dominator_predecessors_unique {E : V → V → Prop} {b z p q v : V}
    (acyclic : Acyclic E) (flow : Flow E b) (drains : ∀ x, Reach E x z)
    (pEdge : E p v) (qEdge : E q v)
    (pDom : Dominates E b p z) (qDom : Dominates E b q z) : p = q := by
  classical
  by_cases same : p = q
  · exact same
  · rcases dominators_chain (flow z) pDom qDom with first | second
    · exact False.elim (dag_two_ordered_predecessors_impossible acyclic (flow p) (flow q)
        (drains v) pEdge qEdge same first qDom)
    · exact False.elim (dag_two_ordered_predecessors_impossible acyclic (flow q) (flow p)
        (drains v) qEdge pEdge (Ne.symm same) second pDom)

/-- If every vertex either dominates the sink or has two predecessors,
well-founded predecessor induction forces every vertex to dominate it.
This is the structural step that rules out branching in a terminal fan. -/
theorem dag_terminal_every_vertex_dominates (vertices : FiniteListing V)
    {E : V → V → Prop} {b z : V} (acyclic : Acyclic E) (flow : Flow E b)
    (drains : ∀ x, Reach E x z)
    (terminal : ∀ v, Dominates E b v z ∨ AtLeastTwoPredecessors E v) :
    ∀ v, Dominates E b v z := by
  intro v
  apply (finite_acyclic_wellFounded vertices.elements vertices.complete acyclic).induction v
  intro target ih
  rcases terminal target with dom | two
  · exact dom
  · obtain ⟨p, q, pEdge, qEdge, different⟩ := two
    exact False.elim (different (dag_sink_dominator_predecessors_unique acyclic flow drains
      pEdge qEdge (ih p pEdge) (ih q qEdge)))

theorem dag_all_sink_dominators_unary {E : V → V → Prop} {b z : V}
    (acyclic : Acyclic E) (flow : Flow E b) (drains : ∀ x, Reach E x z)
    (allDom : ∀ v, Dominates E b v z) :
    ∀ v p q, E p v → E q v → p = q :=
  fun _ _ _ first second => dag_sink_dominator_predecessors_unique acyclic flow drains
    first second (allDom _) (allDom _)

theorem dag_all_sink_dominators_hamiltonian {E : V → V → Prop} {b z : V}
    (flow : Flow E b) (allDom : ∀ v, Dominates E b v z) :
    ∃ xs, Path E b xs z ∧ ∀ v, v ∈ xs ++ [z] := by
  obtain ⟨xs, path⟩ := reach_has_path (flow z)
  exact ⟨xs, path, fun v => dominates_iff_paths.mp (allDom v) xs path⟩

end ReducibleFlow.Formal

