module
public import MarkedDAGSourceSupportBijection
public import RefinedDAGBoundaries

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem selection_size_monotone (labels : List V) (P Q : V → Prop) (contained : ∀ v, P v → Q v) :
    selectionSize labels P ≤ selectionSize labels Q := by
  unfold selectionSize
  induction labels with
  | nil => exact Nat.le_refl _
  | cons v labels ih =>
    by_cases p : P v
    · have q := contained v p
      simpa [p, q] using Nat.succ_le_succ ih
    · by_cases q : Q v
      · simp [p, q]
        omega
      · simpa [p, q] using ih

theorem graph_monopoly_le_indegree (vertices : FiniteListing V) (E : V → V → Prop) (r : V) :
    graphMonopolyCount vertices E r ≤ graphInDegree vertices E r :=
  selection_size_monotone vertices.elements _ _ (fun _ only => only.1)

theorem marked_dag_no_sources (vertices : FiniteListing V) (r : V) (l d o : Nat) :
    MarkedDAGSourceSinkCount vertices r 0 l d o = 0 := by
  apply cardinality_empty
  intro graph
  have positive := dag_source_count_positive vertices r graph.val.val
  have zero := graph.property.1
  omega

theorem marked_dag_source_sink_count_above_bound (vertices : FiniteListing V) (r : V) (k l d o : Nat)
    (large : vertices.elements.length < k ∨ vertices.elements.length < l ∨
      vertices.elements.length < d ∨ vertices.elements.length < o) :
    MarkedDAGSourceSinkCount vertices r k l d o = 0 := by
  apply cardinality_empty
  intro graph
  have sources := selection_size_bound vertices.elements (Source graph.val.val.val)
  have sinks := selection_size_bound vertices.elements (Sink graph.val.val.val)
  have indegree := selection_size_bound vertices.elements (fun a => graph.val.val.val a r)
  have monopoly := selection_size_bound vertices.elements (OnlyOutputNeighbor graph.val.val.val r)
  have counts := graph.property
  change selectionSize vertices.elements (Source graph.val.val.val) = k ∧
    selectionSize vertices.elements (Sink graph.val.val.val) = l ∧
    selectionSize vertices.elements (fun a => graph.val.val.val a r) = d ∧
    selectionSize vertices.elements (OnlyOutputNeighbor graph.val.val.val r) = o at counts
  omega

theorem marked_dag_excess_monopoly (vertices : FiniteListing V) (r : V) (k l d o : Nat) (large : d < o) :
    MarkedDAGSourceSinkCount vertices r k l d o = 0 := by
  apply cardinality_empty
  intro graph
  have bounded := graph_monopoly_le_indegree vertices graph.val.val.val r
  rw [graph.property.2.2.1, graph.property.2.2.2] at bounded
  omega

theorem marked_dag_source_sink_number_zero (k l d o : Nat) :
    MarkedDAGSourceSinkNumber 0 k l d o = 0 := rfl

theorem marked_dag_source_sink_number_one (k l d o : Nat) :
    MarkedDAGSourceSinkNumber 1 k l d o = if k = 1 ∧ l = 1 ∧ d = 0 ∧ o = 0 then 1 else 0 := by
  let vertices := finListing 0
  let core : DAGraph (Fin 0) := ⟨fun _ _ => False, fun _ _ edge _ => edge⟩
  let graph : MarkedSinkDAG (Option (Fin 0)) none := (adjoinIsolatedMarkedDAG core).val
  have unique : ∀ other : MarkedSinkDAG (Option (Fin 0)) none, other = graph := by
    intro other
    apply Subtype.ext
    apply Subtype.ext
    funext a b
    cases a with
    | none =>
      apply propext
      exact ⟨fun edge => other.property b edge, False.elim⟩
    | some a => exact Fin.elim0 a
  have graphs := finite_listing_unique (markedSinkDAGListing (optionListing vertices) none) graph unique
  have sources : selectionSize (optionListing vertices).elements (Source graph.val.val) = 1 :=
    (isolated_mark_source_count vertices core.val).trans (by rfl)
  have sinks : selectionSize (optionListing vertices).elements (Sink graph.val.val) = 1 :=
    (isolated_mark_sink_count vertices core.val).trans (by rfl)
  have indegree : graphInDegree (optionListing vertices) graph.val.val none = 0 :=
    (graph_in_degree_zero_iff_source (optionListing vertices) graph.val.val none).mpr (isolated_mark_source core.val)
  have monopoly : graphMonopolyCount (optionListing vertices) graph.val.val none = 0 :=
    graph_monopoly_zero_at_source _ _ none (isolated_mark_source core.val)
  change MarkedDAGSourceSinkCount (optionListing vertices) none k l d o = _
  unfold MarkedDAGSourceSinkCount
  rw [cardinality_from_listing, subtypeListing_length, graphs]
  by_cases accepted : k = 1 ∧ l = 1 ∧ d = 0 ∧ o = 0
  · have hit : selectionSize (optionListing vertices).elements (Source graph.val.val) = k ∧
        selectionSize (optionListing vertices).elements (Sink graph.val.val) = l ∧
        graphInDegree (optionListing vertices) graph.val.val none = d ∧
        graphMonopolyCount (optionListing vertices) graph.val.val none = o := by omega
    simp [hit, accepted]
  · have miss : ¬ (selectionSize (optionListing vertices).elements (Source graph.val.val) = k ∧
        selectionSize (optionListing vertices).elements (Sink graph.val.val) = l ∧
        graphInDegree (optionListing vertices) graph.val.val none = d ∧
        graphMonopolyCount (optionListing vertices) graph.val.val none = o) := by omega
    simp [miss, accepted]

end ReducibleFlow.Formal

