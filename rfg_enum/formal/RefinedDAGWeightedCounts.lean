module
public import RefinedDAGSourceLayerCounting
public import RefinedDAGRelabeling
public import IntegerPairWeightedTagGrouping
public import FixedMarkedSinkCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {A : Type u} {B : Type w}

open Classical

theorem finite_listing_indicator_count_integer (vertices : FiniteListing V) (P : V → Prop) [DecidablePred P] :
    (vertices.elements.map (fun v => if P v then (1 : Int) else 0)).sum =
      (finiteCardinality ⟨subtypeListing vertices P⟩ : Int) := by
  have weighted := weighted_subtype_sum_integer vertices P (fun _ => (1 : Int))
  have constant := finite_listing_constant_integer (subtypeListing vertices P) (1 : Int)
  rw [Int.one_mul] at constant
  exact weighted.symm.trans constant

theorem dag_source_sink_indicator_count (vertices : FiniteListing V) (k l : Nat) :
    ((acyclicGraphListing vertices).elements.map (fun graph =>
      if selectionSize vertices.elements (Source graph.val) = k ∧ selectionSize vertices.elements (Sink graph.val) = l
      then (1 : Int) else 0)).sum = (DAGSourceSinkCount vertices k l : Int) :=
  finite_listing_indicator_count_integer (acyclicGraphListing vertices) (fun graph =>
    selectionSize vertices.elements (Source graph.val) = k ∧ selectionSize vertices.elements (Sink graph.val) = l)

theorem dag_source_sink_weighted_sum (vertices : FiniteListing V) (value : Nat → Nat → Int) :
    ((acyclicGraphListing vertices).elements.map (fun graph =>
      value (selectionSize vertices.elements (Source graph.val)) (selectionSize vertices.elements (Sink graph.val)))).sum =
      IntPrefixSum (vertices.elements.length + 1) (fun k => IntPrefixSum (vertices.elements.length + 1)
        (fun l => (DAGSourceSinkCount vertices k l : Int) * value k l)) := by
  have grouped := integer_pair_weighted_tag_grouping (acyclicGraphListing vertices).elements
    (vertices.elements.length + 1) (vertices.elements.length + 1)
    (fun graph => selectionSize vertices.elements (Source graph.val))
    (fun graph => selectionSize vertices.elements (Sink graph.val))
    (fun graph _ => ⟨Nat.lt_succ_of_le (selection_size_bound _ _), Nat.lt_succ_of_le (selection_size_bound _ _)⟩)
    (fun _ => (1 : Int)) value
  simp only [Int.one_mul] at grouped
  refine grouped.trans ?_
  apply int_prefix_sum_congr
  intro k _
  apply int_prefix_sum_congr
  intro l _
  rw [dag_source_sink_indicator_count]

theorem exact_dag_source_layer_refined_weighted_sum (first : FiniteListing A) (second : FiniteListing B)
    (value : Nat → Int) :
    ((exactDAGSourceLayerGraphListing first second).elements.map (fun graph =>
      value (selectionSize (sumListing first second).elements (Sink graph.val)))).sum =
      IntPrefixSum (first.elements.length + 1) (fun i =>
        IntPrefixSum (second.elements.length + 1) (fun m => IntPrefixSum (second.elements.length + 1) (fun l =>
          (DAGSourceSinkCount second m l : Int) * ((Binomial first.elements.length i : Int) *
            (CoverageLiftNumber (first.elements.length - i) (second.elements.length - m) m : Int) * value (i + l))))) := by
  rw [exact_dag_source_layer_sink_weighted_sum, int_prefix_sum_list_exchange]
  apply int_prefix_sum_congr
  intro i _
  exact dag_source_sink_weighted_sum second (fun m l => (Binomial first.elements.length i : Int) *
    (CoverageLiftNumber (first.elements.length - i) (second.elements.length - m) m : Int) * value (i + l))

end ReducibleFlow.Formal

