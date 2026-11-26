module
public import DAGSourceSupportBijection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {A : Type u} {B : Type w}

open Classical

noncomputable def dagSourceLayerNumericWeight (k t : Nat) (value : Nat → Int) : Int :=
  IntPrefixSum (k + 1) (fun i => IntPrefixSum (t + 1) (fun m => IntPrefixSum (t + 1) (fun l =>
    (DAGSourceSinkNumber t m l : Int) * ((Binomial k i : Int) *
      (CoverageLiftNumber (k - i) (t - m) m : Int) * value (i + l)))))

theorem exact_source_layer_weight_by_size (first : FiniteListing A) (second : FiniteListing B)
    (value : Nat → Int) :
    ((exactDAGSourceLayerGraphListing first second).elements.map (fun graph =>
      value (selectionSize (sumListing first second).elements (Sink graph.val)))).sum =
        dagSourceLayerNumericWeight first.elements.length second.elements.length value := by
  rw [exact_dag_source_layer_refined_weighted_sum]
  unfold dagSourceLayerNumericWeight
  apply int_prefix_sum_congr
  intro i _
  apply int_prefix_sum_congr
  intro m _
  apply int_prefix_sum_congr
  intro l _
  rw [dag_source_sink_count_by_size]

theorem selected_source_layer_weight_by_size (vertices : FiniteListing V) (selected : V → Prop)
    (value : Nat → Int) :
    ((exactDAGSourceLayerGraphListing (subtypeListing vertices selected)
      (subtypeListing vertices (fun v => ¬ selected v))).elements.map (fun graph =>
        value (selectionSize (sumListing (subtypeListing vertices selected)
          (subtypeListing vertices (fun v => ¬ selected v))).elements (Sink graph.val)))).sum =
      dagSourceLayerNumericWeight (selectionSize vertices.elements selected)
        (vertices.elements.length - selectionSize vertices.elements selected) value := by
  have sizes := subset_and_complement_size vertices selected
  rw [selection_size_listing] at sizes
  have remaining : (subtypeListing vertices (fun v => ¬ selected v)).elements.length =
      vertices.elements.length - selectionSize vertices.elements selected := by omega
  rw [exact_source_layer_weight_by_size, selection_size_listing, remaining]

theorem dag_source_sink_weighted_peeling (vertices : FiniteListing V) (value : Nat → Nat → Int) :
    ((acyclicGraphListing vertices).elements.map (fun graph =>
      value (selectionSize vertices.elements (Source graph.val)) (selectionSize vertices.elements (Sink graph.val)))).sum =
      IntPrefixSum (vertices.elements.length + 1) (fun k => (Binomial vertices.elements.length k : Int) *
        dagSourceLayerNumericWeight k (vertices.elements.length - k) (value k)) := by
  rw [dag_source_support_weighted_sum]
  have moved := congrArg List.sum (List.map_congr_left
    (l := (predicateListing vertices.elements vertices.complete).elements)
    (fun selected _ => selected_source_layer_weight_by_size vertices selected (value (selectionSize vertices.elements selected))))
  refine moved.trans ?_
  have predicates : (predicateListing vertices.elements vertices.complete).elements = predicateCandidates vertices.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup vertices.nodup)
  rw [predicates]
  exact subset_integer_size_sum vertices (fun k => dagSourceLayerNumericWeight k (vertices.elements.length - k) (value k))

theorem int_prefix_sum_constant_zero (n : Nat) : IntPrefixSum n (fun _ => (0 : Int)) = 0 :=
  sum_map_zero_integer _

theorem dag_source_layer_numeric_weight_if (k t : Nat) (active : Prop) [Decidable active] (value : Nat → Int) :
    dagSourceLayerNumericWeight k t (fun l => if active then value l else 0) =
      if active then dagSourceLayerNumericWeight k t value else 0 := by
  unfold dagSourceLayerNumericWeight
  by_cases chosen : active
  · simp only [if_pos chosen]
  · simp only [if_neg chosen, Int.mul_zero, int_prefix_sum_constant_zero]

theorem dag_source_layer_numeric_weight_indicator (j t k l : Nat) :
    dagSourceLayerNumericWeight j t (fun s => if j = k ∧ s = l then (1 : Int) else 0) =
      if j = k then dagSourceLayerNumericWeight j t (fun s => if s = l then (1 : Int) else 0) else 0 := by
  have split : (fun s => if j = k ∧ s = l then (1 : Int) else 0) =
      (fun s => if j = k then (if s = l then (1 : Int) else 0) else 0) := by
    funext s
    by_cases same : j = k <;> by_cases sink : s = l <;> simp [same, sink]
  rw [split]
  exact dag_source_layer_numeric_weight_if j t (j = k) _

theorem dag_source_sink_number_source_recurrence (n k l : Nat) (bounded : k ≤ n) :
    (DAGSourceSinkNumber n k l : Int) = (Binomial n k : Int) *
      dagSourceLayerNumericWeight k (n - k) (fun s => if s = l then (1 : Int) else 0) := by
  change (DAGSourceSinkCount (finListing n) k l : Int) = _
  rw [← dag_source_sink_indicator_count (finListing n) k l,
    dag_source_sink_weighted_peeling (finListing n) (fun j s => if j = k ∧ s = l then (1 : Int) else 0),
    fin_listing_length]
  have masks := int_prefix_sum_congr (n + 1) _ _ (fun j _ =>
    (show (Binomial n j : Int) * dagSourceLayerNumericWeight j (n - j)
        (fun s => if j = k ∧ s = l then (1 : Int) else 0) =
      if j = k then (Binomial n j : Int) * dagSourceLayerNumericWeight j (n - j)
        (fun s => if s = l then (1 : Int) else 0) else 0 from by
      rw [dag_source_layer_numeric_weight_indicator]
      by_cases same : j = k
      · rw [if_pos same, if_pos same]
      · rw [if_neg same, if_neg same, Int.mul_zero]))
  exact masks.trans (int_prefix_sum_single (n + 1) k (by omega)
    (fun j => (Binomial n j : Int) * dagSourceLayerNumericWeight j (n - j)
      (fun s => if s = l then (1 : Int) else 0)))

end ReducibleFlow.Formal

