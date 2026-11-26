module
public import FixedMarkSubsetGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem non_source_marked_dag_weighted_peeling (vertices : FiniteListing V) (r : V)
    (value : Nat → Nat → Nat → Nat → Int) :
    ((markedSinkDAGListing vertices r).elements.map (fun graph =>
      if ¬ Source graph.val.val r then value (selectionSize vertices.elements (Source graph.val.val))
        (selectionSize vertices.elements (Sink graph.val.val))
        (graphInDegree vertices graph.val.val r) (graphMonopolyCount vertices graph.val.val r) else 0)).sum =
      IntPrefixSum vertices.elements.length (fun k => (Binomial (vertices.elements.length - 1) k : Int) *
        markedSourceLayerNumericWeight k (vertices.elements.length - k) (value k)) := by
  rw [marked_dag_source_support_integer_sum]
  have points (selected : V → Prop) :
      ((markedSourceSupportedDAGListing vertices r selected).elements.map (fun graph =>
        if ¬ Source graph.val.val.val r then value (selectionSize vertices.elements (Source graph.val.val.val))
          (selectionSize vertices.elements (Sink graph.val.val.val))
          (graphInDegree vertices graph.val.val.val r) (graphMonopolyCount vertices graph.val.val.val r) else 0)).sum =
      if ¬ selected r then markedSourceLayerNumericWeight (selectionSize vertices.elements selected)
        (vertices.elements.length - selectionSize vertices.elements selected)
        (value (selectionSize vertices.elements selected)) else 0 := by
    by_cases outside : ¬ selected r
    · rw [if_pos outside]
      have weights : (fun graph : MarkedSourceSupportedDAG V r selected =>
          if ¬ Source graph.val.val.val r then value (selectionSize vertices.elements (Source graph.val.val.val))
            (selectionSize vertices.elements (Sink graph.val.val.val))
            (graphInDegree vertices graph.val.val.val r) (graphMonopolyCount vertices graph.val.val.val r) else 0) =
        (fun graph => value (selectionSize vertices.elements selected)
          (selectionSize vertices.elements (Sink graph.val.val.val))
          (graphInDegree vertices graph.val.val.val r) (graphMonopolyCount vertices graph.val.val.val r)) := by
        funext graph
        rw [graph.val.property, if_pos outside]
      exact (congrArg (fun weight =>
        ((markedSourceSupportedDAGListing vertices r selected).elements.map weight).sum) weights).trans
          (marked_source_supported_weight_by_size vertices selected r outside (value (selectionSize vertices.elements selected)))
    · rw [if_neg outside]
      have weights : (fun graph : MarkedSourceSupportedDAG V r selected =>
          if ¬ Source graph.val.val.val r then value (selectionSize vertices.elements (Source graph.val.val.val))
            (selectionSize vertices.elements (Sink graph.val.val.val))
            (graphInDegree vertices graph.val.val.val r) (graphMonopolyCount vertices graph.val.val.val r) else 0) =
        (fun _ => (0 : Int)) := by
        funext graph
        rw [graph.val.property, if_neg outside]
      rw [weights, sum_map_zero_integer]
  exact (congrArg List.sum (List.map_congr_left (fun selected _ => points selected))).trans
    (fixed_mark_subset_integer_size_sum vertices r (fun k =>
      markedSourceLayerNumericWeight k (vertices.elements.length - k) (value k)))

theorem marked_source_layer_numeric_weight_indicator (j t k l d o : Nat) :
    markedSourceLayerNumericWeight j t (fun s e v => if j = k ∧ s = l ∧ e = d ∧ v = o then (1 : Int) else 0) =
      if j = k then markedSourceLayerNumericWeight j t (fun s e v => if s = l ∧ e = d ∧ v = o then (1 : Int) else 0)
        else 0 := by
  have split : (fun s e v => if j = k ∧ s = l ∧ e = d ∧ v = o then (1 : Int) else 0) =
      (fun s e v => if j = k then (if s = l ∧ e = d ∧ v = o then (1 : Int) else 0) else 0) := by
    funext s e v
    by_cases same : j = k <;> simp only [same, true_and, false_and, if_true, if_false]
  rw [split]
  exact marked_source_layer_numeric_weight_if j t (j = k) _

theorem marked_dag_positive_indegree_source_recurrence (vertices : FiniteListing V) (r : V) (k l d o : Nat)
    (positive : 0 < d) (bounded : k < vertices.elements.length) :
    (MarkedDAGSourceSinkCount vertices r k l d o : Int) =
      (Binomial (vertices.elements.length - 1) k : Int) *
        markedSourceLayerNumericWeight k (vertices.elements.length - k)
          (fun s e v => if s = l ∧ e = d ∧ v = o then (1 : Int) else 0) := by
  rw [← marked_dag_source_sink_indicator_count vertices r k l d o]
  have weights : (fun graph : MarkedSinkDAG V r =>
        if selectionSize vertices.elements (Source graph.val.val) = k ∧
          selectionSize vertices.elements (Sink graph.val.val) = l ∧
          graphInDegree vertices graph.val.val r = d ∧ graphMonopolyCount vertices graph.val.val r = o
        then (1 : Int) else 0) =
      (fun graph => if ¬ Source graph.val.val r then
        (if selectionSize vertices.elements (Source graph.val.val) = k ∧
          selectionSize vertices.elements (Sink graph.val.val) = l ∧
          graphInDegree vertices graph.val.val r = d ∧ graphMonopolyCount vertices graph.val.val r = o
        then (1 : Int) else 0) else 0) := by
    funext graph
    by_cases hit : selectionSize vertices.elements (Source graph.val.val) = k ∧
      selectionSize vertices.elements (Sink graph.val.val) = l ∧
      graphInDegree vertices graph.val.val r = d ∧ graphMonopolyCount vertices graph.val.val r = o
    · have outside : ¬ Source graph.val.val r := by
        intro source
        have zero := (graph_in_degree_zero_iff_source vertices graph.val.val r).mpr source
        rw [hit.2.2.1] at zero
        omega
      rw [if_pos hit, if_pos outside]
    · simp only [if_neg hit]
      split <;> rfl
  rw [weights, non_source_marked_dag_weighted_peeling vertices r
    (fun j s e v => if j = k ∧ s = l ∧ e = d ∧ v = o then (1 : Int) else 0)]
  have masks := int_prefix_sum_congr vertices.elements.length _ _ (fun j _ =>
    (show (Binomial (vertices.elements.length - 1) j : Int) *
        markedSourceLayerNumericWeight j (vertices.elements.length - j)
          (fun s e v => if j = k ∧ s = l ∧ e = d ∧ v = o then (1 : Int) else 0) =
      if j = k then (Binomial (vertices.elements.length - 1) j : Int) *
        markedSourceLayerNumericWeight j (vertices.elements.length - j)
          (fun s e v => if s = l ∧ e = d ∧ v = o then (1 : Int) else 0) else 0 from by
      rw [marked_source_layer_numeric_weight_indicator]
      by_cases same : j = k
      · rw [if_pos same, if_pos same]
      · rw [if_neg same, if_neg same, Int.mul_zero]))
  exact masks.trans (int_prefix_sum_single vertices.elements.length k bounded (fun j =>
    (Binomial (vertices.elements.length - 1) j : Int) * markedSourceLayerNumericWeight j (vertices.elements.length - j)
      (fun s e v => if s = l ∧ e = d ∧ v = o then (1 : Int) else 0)))

theorem marked_dag_source_sink_number_positive_recurrence (n k l d o : Nat)
    (positive : 0 < d) (bounded : k < n + 1) :
    (MarkedDAGSourceSinkNumber (n + 1) k l d o : Int) = (Binomial n k : Int) *
      markedSourceLayerNumericWeight k (n + 1 - k)
        (fun s e v => if s = l ∧ e = d ∧ v = o then (1 : Int) else 0) := by
  have size : (optionListing (finListing n)).elements.length = n + 1 := by rw [option_listing_size, fin_listing_length]
  have small : k < (optionListing (finListing n)).elements.length := by rw [size]; exact bounded
  have formula := marked_dag_positive_indegree_source_recurrence (optionListing (finListing n)) none k l d o positive small
  rw [size, Nat.add_sub_cancel] at formula
  exact formula

theorem marked_dag_zero_indegree_source_recurrence (n k l : Nat) (bounded : k ≤ n) :
    (MarkedDAGSourceSinkNumber (n + 1) (k + 1) (l + 1) 0 0 : Int) =
      (Binomial n k : Int) * dagSourceLayerNumericWeight k (n - k)
        (fun s => if s = l then (1 : Int) else 0) := by
  rw [marked_dag_source_sink_number_zero_indegree, if_pos (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact dag_source_sink_number_source_recurrence n k l bounded

end ReducibleFlow.Formal

