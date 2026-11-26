module
public import IsolatedMarkedDAG
public import MarkedDAGWeightedCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev RefinedDAGStratum (vertices : FiniteListing V) (k l : Nat) :=
  {graph : DAGraph V // selectionSize vertices.elements (Source graph.val) = k ∧
    selectionSize vertices.elements (Sink graph.val) = l}

def removeIsolatedMarkedStratum (vertices : FiniteListing V) (k l : Nat)
    (graph : MarkedDAGStratum (optionListing vertices) none (k + 1) (l + 1) 0 0) :
    RefinedDAGStratum vertices k l := by
  let isolated : IsolatedMarkedDAG V := ⟨graph.val,
    (graph_in_degree_zero_iff_source (optionListing vertices) graph.val.val.val none).mp graph.property.2.2.1⟩
  let core := removeIsolatedMarkedDAG isolated
  have sources := isolated_mark_source_count vertices core.val
  have sinks := isolated_mark_sink_count vertices core.val
  have same : isolatedMarkRelation core.val = graph.val.val.val :=
    isolated_mark_relation_roundtrip graph.val.val.val isolated.property graph.val.property
  rw [same, graph.property.1] at sources
  rw [same, graph.property.2.1] at sinks
  exact ⟨core, by omega, by omega⟩

def adjoinIsolatedMarkedStratum (vertices : FiniteListing V) (k l : Nat)
    (graph : RefinedDAGStratum vertices k l) :
    MarkedDAGStratum (optionListing vertices) none (k + 1) (l + 1) 0 0 :=
  ⟨(adjoinIsolatedMarkedDAG graph.val).val, by
    have count := isolated_mark_source_count vertices graph.val.val
    rw [graph.property.1] at count
    exact count.trans (Nat.add_comm 1 k), by
    have count := isolated_mark_sink_count vertices graph.val.val
    rw [graph.property.2] at count
    exact count.trans (Nat.add_comm 1 l),
    (graph_in_degree_zero_iff_source (optionListing vertices) (isolatedMarkRelation graph.val.val) none).mpr
      (isolated_mark_source graph.val.val),
    graph_monopoly_zero_at_source (optionListing vertices) (isolatedMarkRelation graph.val.val) none
      (isolated_mark_source graph.val.val)⟩

theorem remove_adjoin_isolated_marked_stratum (vertices : FiniteListing V) (k l : Nat)
    (graph : RefinedDAGStratum vertices k l) :
    removeIsolatedMarkedStratum vertices k l (adjoinIsolatedMarkedStratum vertices k l graph) = graph :=
  Subtype.ext (Subtype.ext rfl)

theorem adjoin_remove_isolated_marked_stratum (vertices : FiniteListing V) (k l : Nat)
    (graph : MarkedDAGStratum (optionListing vertices) none (k + 1) (l + 1) 0 0) :
    adjoinIsolatedMarkedStratum vertices k l (removeIsolatedMarkedStratum vertices k l graph) = graph :=
  Subtype.ext (Subtype.ext (Subtype.ext (isolated_mark_relation_roundtrip graph.val.val.val
    ((graph_in_degree_zero_iff_source (optionListing vertices) graph.val.val.val none).mp graph.property.2.2.1)
    graph.val.property)))

theorem marked_dag_source_sink_isolated_count (vertices : FiniteListing V) (k l : Nat) :
    MarkedDAGSourceSinkCount (optionListing vertices) none (k + 1) (l + 1) 0 0 =
      DAGSourceSinkCount vertices k l := by
  apply cardinality_bijection _ _ (removeIsolatedMarkedStratum vertices k l)
    (adjoinIsolatedMarkedStratum vertices k l)
  · exact adjoin_remove_isolated_marked_stratum vertices k l
  · exact remove_adjoin_isolated_marked_stratum vertices k l

theorem marked_dag_zero_indegree_no_sources (vertices : FiniteListing V) (r : V) (l o : Nat) :
    MarkedDAGSourceSinkCount vertices r 0 l 0 o = 0 := by
  apply cardinality_empty
  intro graph
  have source := (graph_in_degree_zero_iff_source vertices graph.val.val.val r).mp graph.property.2.2.1
  exact selection_size_zero_no_member graph.property.1 (vertices.complete r) source

theorem marked_dag_no_sinks (vertices : FiniteListing V) (r : V) (k d o : Nat) :
    MarkedDAGSourceSinkCount vertices r k 0 d o = 0 := by
  apply cardinality_empty
  intro graph
  exact selection_size_zero_no_member graph.property.2.1 (vertices.complete r) graph.val.property

theorem marked_dag_zero_indegree_count (vertices : FiniteListing V) (k l : Nat) :
    MarkedDAGSourceSinkCount (optionListing vertices) none k l 0 0 =
      if 0 < k ∧ 0 < l then DAGSourceSinkCount vertices (k - 1) (l - 1) else 0 := by
  cases k with
  | zero => rw [marked_dag_zero_indegree_no_sources, if_neg (by omega)]
  | succ k =>
    cases l with
    | zero => rw [marked_dag_no_sinks, if_neg (by omega)]
    | succ l => rw [if_pos (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel,
        marked_dag_source_sink_isolated_count]

theorem marked_dag_source_sink_number_zero_indegree (n k l : Nat) :
    MarkedDAGSourceSinkNumber (n + 1) k l 0 0 =
      if 0 < k ∧ 0 < l then DAGSourceSinkNumber n (k - 1) (l - 1) else 0 := by
  rw [MarkedDAGSourceSinkNumber, marked_dag_zero_indegree_count]
  by_cases present : 0 < k ∧ 0 < l
  · rw [if_pos present, if_pos present, dag_source_sink_count_by_size]
    simp only [finListing, List.length_finRange]
  · rw [if_neg present, if_neg present]

end ReducibleFlow.Formal

