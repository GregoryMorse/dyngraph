module
public import MarkedSourceLayerRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {A B V : Type u}

open Classical

noncomputable def markedSourceLayerNumericWeight (k t : Nat) (value : Nat → Nat → Nat → Int) : Int :=
  IntPrefixSum (t + 1) (fun m => IntPrefixSum (t + 1) (fun l => IntPrefixSum (t + 1) (fun d =>
    IntPrefixSum (t + 1) (fun o => (MarkedDAGSourceSinkNumber t m l d o : Int) *
      IntPrefixSum (k + 1) (fun i => (Binomial k i : Int) *
        IntPrefixSum (k + 1) (fun h => IntPrefixSum (k + 1) (fun j =>
          (if d = 0 → 0 < h then markedShootingKernel (k - i) (m - (if d = 0 then 1 else 0))
            ((t - 1) - (m - (if d = 0 then 1 else 0))) h j else 0) * value (i + l) (h + d) (j + o))))))))

theorem exact_marked_source_layer_weight_by_size (first : FiniteListing A) (second : FiniteListing B)
    (r : B) (value : Nat → Nat → Nat → Int) :
    ((exactMarkedSourceLayerListing first second r).elements.map (fun graph =>
      value (selectionSize (sumListing first second).elements (Sink graph.val.val))
        (graphInDegree (sumListing first second) graph.val.val (.inr r))
        (graphMonopolyCount (sumListing first second) graph.val.val (.inr r)))).sum =
      markedSourceLayerNumericWeight first.elements.length second.elements.length value := by
  let complement := subtypeListing second (fun b => b ≠ r)
  let labels := sinkOptionLabels r
  have mark : labels.forward r = none := sink_option_labels_sink r
  have same := bijection_listing_length second (optionListing complement)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [exact_marked_layer_relabel_integer_sum first second first (optionListing complement)
    (LabelIso.identity A) labels r none mark value,
    exact_marked_source_layer_refined_weighted_sum first complement value]
  change markedSourceLayerNumericWeight first.elements.length (optionListing complement).elements.length value = _
  rw [← same]

theorem marked_source_supported_weight_by_size (vertices : FiniteListing V) (selected : V → Prop)
    (r : V) (outside : ¬ selected r) (value : Nat → Nat → Nat → Int) :
    ((markedSourceSupportedDAGListing vertices r selected).elements.map (fun graph =>
      value (selectionSize vertices.elements (Sink graph.val.val.val))
        (graphInDegree vertices graph.val.val.val r) (graphMonopolyCount vertices graph.val.val.val r))).sum =
      markedSourceLayerNumericWeight (selectionSize vertices.elements selected)
        (vertices.elements.length - selectionSize vertices.elements selected) value := by
  have moved := weighted_sum_relabel_integer (markedSourceSupportedDAGListing vertices r selected)
    (exactMarkedSourceLayerListing (subtypeListing vertices selected)
      (subtypeListing vertices (fun v => ¬ selected v)) ⟨r, outside⟩)
    (markedSourceSupportExactLayerLabels selected r outside)
    (fun graph => value (selectionSize vertices.elements (Sink graph.val.val.val))
      (graphInDegree vertices graph.val.val.val r) (graphMonopolyCount vertices graph.val.val.val r))
    (fun graph => value (selectionSize (sumListing (subtypeListing vertices selected)
        (subtypeListing vertices (fun v => ¬ selected v))).elements (Sink graph.val.val))
      (graphInDegree (sumListing (subtypeListing vertices selected)
        (subtypeListing vertices (fun v => ¬ selected v))) graph.val.val (.inr ⟨r, outside⟩))
      (graphMonopolyCount (sumListing (subtypeListing vertices selected)
        (subtypeListing vertices (fun v => ¬ selected v))) graph.val.val (.inr ⟨r, outside⟩)))
    (by
      intro graph
      rw [marked_source_support_layer_sink_count vertices selected r outside graph,
        marked_source_support_layer_indegree vertices selected r outside graph,
        marked_source_support_layer_monopoly vertices selected r outside graph]
      rfl)
  refine moved.trans ?_
  have sizes := subset_and_complement_size vertices selected
  rw [selection_size_listing] at sizes
  have remaining : (subtypeListing vertices (fun v => ¬ selected v)).elements.length =
      vertices.elements.length - selectionSize vertices.elements selected := by omega
  rw [exact_marked_source_layer_weight_by_size, selection_size_listing, remaining]

theorem marked_source_layer_numeric_weight_zero_remainder (k : Nat) (value : Nat → Nat → Nat → Int) :
    markedSourceLayerNumericWeight k 0 value = 0 := by
  unfold markedSourceLayerNumericWeight
  simp only [MarkedDAGSourceSinkNumber, Int.natCast_zero, Int.zero_mul, int_prefix_sum_constant_zero]

theorem marked_source_layer_numeric_weight_if (k t : Nat) (active : Prop) [Decidable active]
    (value : Nat → Nat → Nat → Int) :
    markedSourceLayerNumericWeight k t (fun l d o => if active then value l d o else 0) =
      if active then markedSourceLayerNumericWeight k t value else 0 := by
  unfold markedSourceLayerNumericWeight
  by_cases chosen : active
  · simp only [if_pos chosen]
  · simp only [if_neg chosen, Int.mul_zero, int_prefix_sum_constant_zero]

end ReducibleFlow.Formal

