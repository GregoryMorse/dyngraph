module
public import MarkedDAGOptionStatistics
public import MarkedDAGWeightedCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

open Classical

theorem exact_marked_source_layer_weighted_sum (first : FiniteListing A) (ordinary : FiniteListing B)
    (value : Nat → Nat → Nat → Int) :
    ((exactMarkedSourceLayerListing first (optionListing ordinary) none).elements.map (fun graph =>
      value (selectionSize (sumListing first (optionListing ordinary)).elements (Sink graph.val.val))
        (graphInDegree (sumListing first (optionListing ordinary)) graph.val.val (.inr none))
        (graphMonopolyCount (sumListing first (optionListing ordinary)) graph.val.val (.inr none)))).sum =
      ((markedSinkDAGListing (optionListing ordinary) none).elements.map (fun core =>
        IntPrefixSum (first.elements.length + 1) (fun i => (Binomial first.elements.length i : Int) *
          IntPrefixSum (first.elements.length + 1) (fun d => IntPrefixSum (first.elements.length + 1) (fun o =>
            (if Source core.val.val none → 0 < d then markedShootingKernel (first.elements.length - i)
              (selectionSize ordinary.elements (fun b => Source core.val.val (some b)))
              (ordinary.elements.length - selectionSize ordinary.elements (fun b => Source core.val.val (some b)))
              d o else 0) * value (i + selectionSize (optionListing ordinary).elements (Sink core.val.val))
                (d + graphInDegree (optionListing ordinary) core.val.val none)
                (o + graphMonopolyCount (optionListing ordinary) core.val.val none)))))).sum := by
  have points (graph : ExactMarkedSourceLayerGraph A (Option B) none) :
      value (selectionSize (sumListing first (optionListing ordinary)).elements (Sink graph.val.val))
        (graphInDegree (sumListing first (optionListing ordinary)) graph.val.val (.inr none))
        (graphMonopolyCount (sumListing first (optionListing ordinary)) graph.val.val (.inr none)) =
      value (selectionSize first.elements (matrixIsolatedRows (exactMarkedSourceLayerEncode none graph).snd) +
          selectionSize (optionListing ordinary).elements (Sink (exactMarkedSourceLayerEncode none graph).fst.val.val))
        (selectionSize first.elements (fun a => (exactMarkedSourceLayerEncode none graph).snd.val a none) +
          graphInDegree (optionListing ordinary) (exactMarkedSourceLayerEncode none graph).fst.val.val none)
        (selectionSize first.elements (ColumnOnlyMark (exactMarkedSourceLayerEncode none graph).snd.val) +
          graphMonopolyCount (optionListing ordinary) (exactMarkedSourceLayerEncode none graph).fst.val.val none) := by
    rw [exact_source_columns_sink_count first (optionListing ordinary) graph.val,
      exact_marked_source_columns_indegree first (optionListing ordinary) none graph,
      exact_marked_source_columns_monopoly first (optionListing ordinary) none graph,
      column_only_mark_selection_size]
    rfl
  refine (congrArg List.sum (List.map_congr_left (fun graph _ => points graph))).trans ?_
  refine (exact_marked_source_columns_integer_sum first (optionListing ordinary) none (fun data =>
    value (selectionSize first.elements (matrixIsolatedRows data.snd) +
        selectionSize (optionListing ordinary).elements (Sink data.fst.val.val))
      (selectionSize first.elements (fun a => data.snd.val a none) +
        graphInDegree (optionListing ordinary) data.fst.val.val none)
      (selectionSize first.elements (ColumnOnlyMark data.snd.val) +
        graphMonopolyCount (optionListing ordinary) data.fst.val.val none))).trans ?_
  unfold exactMarkedSourceColumnsListing
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro core _
  exact required_marked_column_weighted_sum first ordinary (Source core.val.val) (fun i d o =>
    value (i + selectionSize (optionListing ordinary).elements (Sink core.val.val))
      (d + graphInDegree (optionListing ordinary) core.val.val none)
      (o + graphMonopolyCount (optionListing ordinary) core.val.val none))

theorem exact_marked_source_layer_refined_weighted_sum (first : FiniteListing A) (ordinary : FiniteListing B)
    (value : Nat → Nat → Nat → Int) :
    ((exactMarkedSourceLayerListing first (optionListing ordinary) none).elements.map (fun graph =>
      value (selectionSize (sumListing first (optionListing ordinary)).elements (Sink graph.val.val))
        (graphInDegree (sumListing first (optionListing ordinary)) graph.val.val (.inr none))
        (graphMonopolyCount (sumListing first (optionListing ordinary)) graph.val.val (.inr none)))).sum =
      IntPrefixSum ((optionListing ordinary).elements.length + 1) (fun m =>
        IntPrefixSum ((optionListing ordinary).elements.length + 1) (fun l =>
          IntPrefixSum ((optionListing ordinary).elements.length + 1) (fun d =>
            IntPrefixSum ((optionListing ordinary).elements.length + 1) (fun o =>
              (MarkedDAGSourceSinkNumber (optionListing ordinary).elements.length m l d o : Int) *
                IntPrefixSum (first.elements.length + 1) (fun i => (Binomial first.elements.length i : Int) *
                  IntPrefixSum (first.elements.length + 1) (fun h => IntPrefixSum (first.elements.length + 1) (fun j =>
                    (if d = 0 → 0 < h then markedShootingKernel (first.elements.length - i)
                      (m - (if d = 0 then 1 else 0))
                      (((optionListing ordinary).elements.length - 1) - (m - (if d = 0 then 1 else 0)))
                      h j else 0) * value (i + l) (h + d) (j + o)))))))) := by
  rw [exact_marked_source_layer_weighted_sum]
  let numeric : Nat → Nat → Nat → Nat → Int := fun m l d o =>
    IntPrefixSum (first.elements.length + 1) (fun i => (Binomial first.elements.length i : Int) *
      IntPrefixSum (first.elements.length + 1) (fun h => IntPrefixSum (first.elements.length + 1) (fun j =>
        (if d = 0 → 0 < h then markedShootingKernel (first.elements.length - i)
          (m - (if d = 0 then 1 else 0))
          (((optionListing ordinary).elements.length - 1) - (m - (if d = 0 then 1 else 0))) h j else 0) *
            value (i + l) (h + d) (j + o))))
  have weights : (fun core : MarkedSinkDAG (Option B) none =>
        IntPrefixSum (first.elements.length + 1) (fun i => (Binomial first.elements.length i : Int) *
          IntPrefixSum (first.elements.length + 1) (fun d => IntPrefixSum (first.elements.length + 1) (fun o =>
            (if Source core.val.val none → 0 < d then markedShootingKernel (first.elements.length - i)
              (selectionSize ordinary.elements (fun b => Source core.val.val (some b)))
              (ordinary.elements.length - selectionSize ordinary.elements (fun b => Source core.val.val (some b)))
              d o else 0) * value (i + selectionSize (optionListing ordinary).elements (Sink core.val.val))
                (d + graphInDegree (optionListing ordinary) core.val.val none)
                (o + graphMonopolyCount (optionListing ordinary) core.val.val none))))) =
      (fun core => numeric (selectionSize (optionListing ordinary).elements (Source core.val.val))
        (selectionSize (optionListing ordinary).elements (Sink core.val.val))
        (graphInDegree (optionListing ordinary) core.val.val none)
        (graphMonopolyCount (optionListing ordinary) core.val.val none)) := by
    funext core
    dsimp only [numeric]
    rw [← graph_in_degree_zero_iff_source (optionListing ordinary) core.val.val none,
      marked_dag_ordinary_free_targets ordinary core.val.val, marked_dag_ordinary_sources ordinary core.val.val]
    by_cases zero : graphInDegree (optionListing ordinary) core.val.val none = 0 <;> simp [zero]
  exact (congrArg (fun weight =>
    ((markedSinkDAGListing (optionListing ordinary) none).elements.map weight).sum) weights).trans
      (marked_dag_source_sink_weighted_sum_by_size (optionListing ordinary) none numeric)

end ReducibleFlow.Formal

