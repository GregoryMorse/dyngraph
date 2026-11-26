module
public import TerminalFanSpine
public import FlatSEM

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem hub_terminal_old_outgoing_unique (vertices : FiniteListing V) {E : V → V → Prop}
    {shoot drain : V → Prop} {b : V} (acyclic : Acyclic E)
    (terminal : TwoRootTerminal (hubRelation E shoot drain) none (some b)) :
    ∀ p q r, E p q → E p r → q = r := by
  obtain ⟨z, source, _, _, _, _, _, _, unary, xs, path, covers⟩ :=
    hub_terminal_spine vertices acyclic terminal
  have relation := spanning_unary_source_word_relation source (path_to_walk path) covers unary
  have nodup := (List.nodup_append.mp (path_vertices_nodup path)).1
  intro p q r first second
  exact word_relation_outgoing_unique nodup
    (relation ▸ first) (relation ▸ second)

theorem hub_terminal_nonhub_outgoing_unique (vertices : FiniteListing V) {E : V → V → Prop}
    {shoot drain : V → Prop} {b : V} (acyclic : Acyclic E)
    (terminal : TwoRootTerminal (hubRelation E shoot drain) none (some b)) :
    ∀ p q r, hubRelation E shoot drain (some p) q →
      hubRelation E shoot drain (some p) r → q = r := by
  obtain ⟨z, sink, _, onlyDrain, _⟩ := hub_terminal_sink_unique vertices acyclic terminal
  intro p q r first second
  cases q with
  | none =>
      cases r with
      | none => rfl
      | some r => exact False.elim (sink r (onlyDrain p first ▸ second))
  | some q =>
      cases r with
      | none => exact False.elim (sink q (onlyDrain p second ▸ first))
      | some r => exact congrArg some (hub_terminal_old_outgoing_unique vertices acyclic terminal p q r first second)

theorem hub_all_shoot_cone_singleton {E : V → V → Prop} {shoot drain : V → Prop}
    (allShoot : ∀ v, shoot v) {x : V} {v : Option V}
    (cone : DominatorCone (hubRelation E shoot drain) none (some x) v) : v = some x := by
  classical
  cases v with
  | none => exact False.elim (dominator_cone_excludes_root (by simp) cone)
  | some v =>
      by_cases same : v = x
      · exact congrArg some same
      · rcases cone with atRoot | atTarget | absent
        · cases atRoot
        · exact atTarget.symm
        · exact False.elim (absent (reach_edge ⟨by simp,
            fun eq => same (Option.some.inj eq), allShoot v⟩))

/-- All-root validity of a flat terminal is derived from the exact fan
edges, via the already proved flat SEM equivalence. -/
theorem hub_terminal_every_header (vertices : FiniteListing V) {E : V → V → Prop}
    {shoot drain : V → Prop} {b : V} (acyclic : Acyclic E)
    (terminal : TwoRootTerminal (hubRelation E shoot drain) none (some b)) :
    ∀ root, T1T2Collapse (hubRelation E shoot drain) root := by
  apply (flat_sem_iff (optionVertexListing vertices).elements (optionVertexListing vertices).complete
    terminal.strong (hub_root_deleted_acyclic acyclic shoot drain)).mpr
  intro x different p d q e pCone _ qCone _ first second
  cases x with
  | none => exact False.elim (different rfl)
  | some x =>
      have pSame := hub_all_shoot_cone_singleton (hub_terminal_all_shoot vertices acyclic terminal) pCone
      have qSame := hub_all_shoot_cone_singleton (hub_terminal_all_shoot vertices acyclic terminal) qCone
      exact hub_terminal_nonhub_outgoing_unique vertices acyclic terminal x d e
        (pSame ▸ first) (qSame ▸ second)

theorem spanning_path_order_unique (vertices : FiniteListing V) {E : V → V → Prop}
    {b z w : V} {xs ys : List V} (acyclic : Acyclic E)
    (outgoing : ∀ p q r, E p q → E p r → q = r)
    (first : Path E b xs z) (second : Path E b ys w)
    (firstOrder : (xs ++ [z]).Perm vertices.elements)
    (secondOrder : (ys ++ [w]).Perm vertices.elements) : z = w ∧ xs = ys := by
  have wIn := firstOrder.mem_iff.mpr (vertices.complete w)
  have zIn := secondOrder.mem_iff.mpr (vertices.complete z)
  obtain ⟨_, _, _, toZ, _, _⟩ := path_split first wIn
  obtain ⟨_, _, _, toW, _, _⟩ := path_split second zIn
  have same := acyclic_reach_antisymm acyclic
    (walk_to_reach (path_to_walk toW)) (walk_to_reach (path_to_walk toZ))
  refine ⟨same, ?_⟩
  subst w
  have length : xs.length = ys.length := by
    have sizes := firstOrder.length_eq.trans secondOrder.length_eq.symm
    simp only [List.length_append, List.length_singleton] at sizes
    omega
  exact functional_walk_same_length outgoing (path_to_walk first) (path_to_walk second) length

theorem hub_terminal_fan_order_unique (vertices : FiniteListing V) {E : V → V → Prop}
    {shoot drain : V → Prop} {b z w : V} {xs ys : List V} (acyclic : Acyclic E)
    (terminal : TwoRootTerminal (hubRelation E shoot drain) none (some b))
    (first : Path E b xs z) (second : Path E b ys w)
    (firstOrder : (xs ++ [z]).Perm vertices.elements)
    (secondOrder : (ys ++ [w]).Perm vertices.elements) : z = w ∧ xs = ys :=
  spanning_path_order_unique vertices acyclic (hub_terminal_old_outgoing_unique vertices acyclic terminal)
    first second firstOrder secondOrder

end ReducibleFlow.Formal

