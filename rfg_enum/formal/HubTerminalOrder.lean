module
public import DAGDominatorOrder
public import InjectiveRestriction

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem hub_terminal_source_unique {E : V → V → Prop} {shoot drain : V → Prop} {b s : V}
    (terminal : TwoRootTerminal (hubRelation E shoot drain) none (some b))
    (source : Source E s) : s = b := by
  classical
  by_cases same : s = b
  · exact same
  · obtain ⟨p, q, pEdge, qEdge, different⟩ :=
      terminal.ordinary (some s) (by simp) (fun eq => same (Option.some.inj eq))
    cases p with
    | none =>
        cases q with
        | none => exact False.elim (different rfl)
        | some q => exact False.elim (source q qEdge)
    | some p => exact False.elim (source p pEdge)

theorem hub_terminal_old_flow (vertices : FiniteListing V) {E : V → V → Prop}
    {shoot drain : V → Prop} {b : V} (acyclic : Acyclic E)
    (terminal : TwoRootTerminal (hubRelation E shoot drain) none (some b)) :
    Source E b ∧ Flow E b ∧ shoot b := by
  obtain ⟨s, source, _⟩ := dag_source_reaches vertices acyclic b
  have atB := hub_terminal_source_unique terminal source
  have bSource : Source E b := atB ▸ source
  refine ⟨bSource, ?_, hub_strong_sources terminal.strong b bSource⟩
  intro v
  obtain ⟨s, source, path⟩ := dag_source_reaches vertices acyclic v
  exact hub_terminal_source_unique terminal source ▸ path

theorem hub_terminal_sink_unique (vertices : FiniteListing V) {E : V → V → Prop}
    {shoot drain : V → Prop} {b : V} (acyclic : Acyclic E)
    (terminal : TwoRootTerminal (hubRelation E shoot drain) none (some b)) :
    ∃ z, Sink E z ∧ drain z ∧ (∀ v, drain v → v = z) ∧ ∀ v, Reach E v z := by
  obtain ⟨z, sink, _⟩ := dag_reaches_sink vertices acyclic b
  have drainsZ := hub_strong_sinks terminal.strong z sink
  obtain ⟨p, _, only⟩ :=
    (two_root_terminal_mark_predecessors (optionVertexListing vertices) terminal).1
  have drainOnly : ∀ v, drain v → v = z := by
    intro v edge
    exact Option.some.inj ((only (some v) edge).trans (only (some z) drainsZ).symm)
  refine ⟨z, sink, drainsZ, drainOnly, ?_⟩
  intro v
  obtain ⟨s, atSink, path⟩ := dag_reaches_sink vertices acyclic v
  exact drainOnly s (hub_strong_sinks terminal.strong s atSink) ▸ path

/-- In the acyclic part of a two-root terminal, every hub-fed vertex
dominates the unique drain. The retained/back-edge partition comes
from literal T1/T2 reducibility at the second protected root. -/
theorem hub_terminal_shoot_dominates {E : V → V → Prop} {shoot drain : V → Prop}
    {b z : V} (acyclic : Acyclic E) (flow : Flow E b) (drains : ∀ v, Reach E v z)
    (drainsZ : drain z)
    (terminal : TwoRootTerminal (hubRelation E shoot drain) none (some b)) :
    ∀ v, shoot v → Dominates E b v z := by
  classical
  obtain ⟨F, _, acyclicF, back⟩ := collapse_hu terminal.atSecond
  have retained : ∀ p q, E p q → F (some p) (some q) := by
    intro p q edge
    by_cases selected : F (some p) (some q)
    · exact selected
    · have dom := dominates_injective_pullback some
        (fun _ _ eq => Option.some.inj eq) (fun _ _ old => old)
        (back (some p) (some q) edge selected)
      exact False.elim (acyclic p q edge (reachable_dominator_reaches (flow p) dom))
  have drainRetained : F (some z) none := by
    by_cases selected : F (some z) none
    · exact selected
    · have dom := back (some z) none drainsZ selected
      rcases dom with atRoot | atTarget | absent
      · cases atRoot
      · cases atTarget
      · exact False.elim (absent (reach_map some
          (fun _ _ edge => ⟨by simp, by simp, edge⟩) (flow z)))
  intro v shootV
  have omitted : ¬ F none (some v) := by
    intro selected
    have oldPath := reach_map some retained (drains v)
    exact acyclicF none (some v) selected (.tail oldPath drainRetained)
  have dom := back none (some v) shootV omitted
  by_cases same : v = z
  · exact same ▸ dominates_self E b z
  · have sinkDom := dominates_of_avoiding_suffix dom (by simp)
        (reach_edge (show deleteVertex (hubRelation E shoot drain) (some v) (some z) none
          from ⟨fun eq => same (Option.some.inj eq).symm, by simp, drainsZ⟩))
    exact dominates_injective_pullback some (fun _ _ eq => Option.some.inj eq)
      (fun _ _ edge => edge) sinkDom

theorem hub_terminal_dom_or_two {E : V → V → Prop} {shoot drain : V → Prop} {b z : V}
    (terminal : TwoRootTerminal (hubRelation E shoot drain) none (some b))
    (shootDom : ∀ v, shoot v → Dominates E b v z) :
    ∀ v, Dominates E b v z ∨ AtLeastTwoPredecessors E v := by
  classical
  intro v
  by_cases atB : v = b
  · exact Or.inl (atB ▸ dominates_root E b z)
  · by_cases shootV : shoot v
    · exact Or.inl (shootDom v shootV)
    · obtain ⟨p, q, pEdge, qEdge, different⟩ :=
        terminal.ordinary (some v) (by simp) (fun eq => atB (Option.some.inj eq))
      cases p with
      | none => exact False.elim (shootV pEdge)
      | some p =>
          cases q with
          | none => exact False.elim (shootV qEdge)
          | some q => exact Or.inr ⟨p, q, pEdge, qEdge, fun eq => different (congrArg some eq)⟩

theorem hub_terminal_spine (vertices : FiniteListing V) {E : V → V → Prop}
    {shoot drain : V → Prop} {b : V} (acyclic : Acyclic E)
    (terminal : TwoRootTerminal (hubRelation E shoot drain) none (some b)) :
    ∃ z, Source E b ∧ Flow E b ∧ Sink E z ∧ drain z ∧
      (∀ v, drain v → v = z) ∧ (∀ v, Reach E v z) ∧
      (∀ v, Dominates E b v z) ∧
      (∀ v p q, E p v → E q v → p = q) ∧
      ∃ xs, Path E b xs z ∧ ∀ v, v ∈ xs ++ [z] := by
  obtain ⟨source, flow, _⟩ := hub_terminal_old_flow vertices acyclic terminal
  obtain ⟨z, sink, drainsZ, onlyDrain, toSink⟩ := hub_terminal_sink_unique vertices acyclic terminal
  have allDom := dag_terminal_every_vertex_dominates vertices acyclic flow toSink
    (hub_terminal_dom_or_two terminal
      (hub_terminal_shoot_dominates acyclic flow toSink drainsZ terminal))
  exact ⟨z, source, flow, sink, drainsZ, onlyDrain, toSink, allDom,
    dag_all_sink_dominators_unary acyclic flow toSink allDom,
    dag_all_sink_dominators_hamiltonian flow allDom⟩

end ReducibleFlow.Formal

