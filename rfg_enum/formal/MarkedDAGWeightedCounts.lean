module
public import MarkedDAGRelabeling
public import IntegerFourTagGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem marked_dag_source_sink_indicator_count (vertices : FiniteListing V) (r : V) (k l d o : Nat) :
    ((markedSinkDAGListing vertices r).elements.map (fun graph =>
      if selectionSize vertices.elements (Source graph.val.val) = k ∧
        selectionSize vertices.elements (Sink graph.val.val) = l ∧
        graphInDegree vertices graph.val.val r = d ∧ graphMonopolyCount vertices graph.val.val r = o
      then (1 : Int) else 0)).sum = (MarkedDAGSourceSinkCount vertices r k l d o : Int) :=
  finite_listing_indicator_count_integer (markedSinkDAGListing vertices r) _

theorem marked_dag_source_sink_weighted_sum (vertices : FiniteListing V) (r : V)
    (value : Nat → Nat → Nat → Nat → Int) :
    ((markedSinkDAGListing vertices r).elements.map (fun graph =>
      value (selectionSize vertices.elements (Source graph.val.val))
        (selectionSize vertices.elements (Sink graph.val.val))
        (graphInDegree vertices graph.val.val r) (graphMonopolyCount vertices graph.val.val r))).sum =
      IntPrefixSum (vertices.elements.length + 1) (fun k =>
        IntPrefixSum (vertices.elements.length + 1) (fun l =>
          IntPrefixSum (vertices.elements.length + 1) (fun d =>
            IntPrefixSum (vertices.elements.length + 1) (fun o =>
              (MarkedDAGSourceSinkCount vertices r k l d o : Int) * value k l d o)))) := by
  have grouped := integer_four_weighted_tag_grouping (markedSinkDAGListing vertices r).elements
    (vertices.elements.length + 1) (vertices.elements.length + 1)
    (vertices.elements.length + 1) (vertices.elements.length + 1)
    (fun graph => selectionSize vertices.elements (Source graph.val.val))
    (fun graph => selectionSize vertices.elements (Sink graph.val.val))
    (fun graph => graphInDegree vertices graph.val.val r)
    (fun graph => graphMonopolyCount vertices graph.val.val r)
    (fun _ _ => ⟨Nat.lt_succ_of_le (selection_size_bound _ _),
      Nat.lt_succ_of_le (selection_size_bound _ _),
      Nat.lt_succ_of_le (selection_size_bound _ _),
      Nat.lt_succ_of_le (selection_size_bound _ _)⟩)
    (fun _ => (1 : Int)) value
  simp only [Int.one_mul] at grouped
  refine grouped.trans ?_
  apply int_prefix_sum_congr
  intro k _
  apply int_prefix_sum_congr
  intro l _
  apply int_prefix_sum_congr
  intro d _
  apply int_prefix_sum_congr
  intro o _
  rw [marked_dag_source_sink_indicator_count]

theorem marked_dag_source_sink_weighted_sum_by_size (vertices : FiniteListing V) (r : V)
    (value : Nat → Nat → Nat → Nat → Int) :
    ((markedSinkDAGListing vertices r).elements.map (fun graph =>
      value (selectionSize vertices.elements (Source graph.val.val))
        (selectionSize vertices.elements (Sink graph.val.val))
        (graphInDegree vertices graph.val.val r) (graphMonopolyCount vertices graph.val.val r))).sum =
      IntPrefixSum (vertices.elements.length + 1) (fun k =>
        IntPrefixSum (vertices.elements.length + 1) (fun l =>
          IntPrefixSum (vertices.elements.length + 1) (fun d =>
            IntPrefixSum (vertices.elements.length + 1) (fun o =>
              (MarkedDAGSourceSinkNumber vertices.elements.length k l d o : Int) * value k l d o)))) := by
  rw [marked_dag_source_sink_weighted_sum]
  apply int_prefix_sum_congr
  intro k _
  apply int_prefix_sum_congr
  intro l _
  apply int_prefix_sum_congr
  intro d _
  apply int_prefix_sum_congr
  intro o _
  rw [marked_dag_source_sink_count_by_size]

end ReducibleFlow.Formal

