module
public import LayerPlainCountStateFuture
public import LayerPlainFullCompositionStep

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- Counting-model bridge to a canonical numerical free-population
state. The direct matrix-only executable successor is still to be
identified; no efficiency claim is made for this mathematical wrapper. -/
noncomputable def layerPlainRawCountSuccessor [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix frees plan selected.val old) : LayerPlainCountState C :=
  layerPlainCountStateOfPlan frees (layerSelectionSuccessor plan selected)
    (layerPlainSummaryValues summary old (layerPlainRawCanonicalCells frees plan selected.val old matrix))

theorem layer_plain_raw_count_successor_population [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0)
    (tag : LayerPlainMergedSourceTag) :
    (layerPlainRawCountSuccessor frees plan selected old summary matrix).populations tag =
      layerNumericPlainRawPopulationPushforward (fun source cell => (matrix source cell).val) tag := by
  unfold layerPlainRawCountSuccessor
  change (tagFiberListing frees (layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
    (fun f => layerDegreePositiveBit ((layerPlainSummaryValues summary old
      (layerPlainRawCanonicalCells frees plan selected.val old matrix)).degree f))) tag).elements.length = _
  rw [layer_plain_raw_population_pushforward_actual,
    layer_plain_raw_canonical_supported frees plan selected.val old summary matrix supported]

theorem layer_plain_raw_count_summary_key (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary)
    (cells : F → Bool × Bool) :
    layerTrackedPlainKey frees (layerPlainSummaryValues summary old cells) =
      layerPlainKeyShift (layerTrackedPlainKey frees old)
        (summary.direct, layerNumericPlainRawReturnIncrement
          (fun source cell => (layerPlainRawMatrix frees plan selected old cells source cell).val),
          layerDegreePositiveBit summary.returnDirect) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact layer_plain_raw_return_indegree_actual frees plan selected old summary cells
    · exact layer_degree_positive_bit_add old.returnDirect summary.returnDirect

theorem layer_plain_raw_count_future_lookup [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0) :
    layerPlainRawCanonicalFuture cones frees layers plan selected old summary key matrix =
      weightedTableLookup
        (layerPlainCountShiftedTable cones layers (layerPlainRawCountSuccessor frees plan selected old summary matrix)
          (layerPlainKeyShift (layerTrackedPlainKey frees old)
            (summary.direct, layerNumericPlainRawReturnIncrement (fun source cell => (matrix source cell).val),
              layerDegreePositiveBit summary.returnDirect))) key := by
  unfold layerPlainRawCanonicalFuture
  rw [layer_plain_count_absolute_lookup, layer_plain_raw_count_summary_key,
    layer_plain_raw_canonical_supported frees plan selected.val old summary matrix supported]
  rfl

/-- The full composition-only outgoing sum now uses canonical free-count
states, exact absolute counter restoration and arbitrary keyed futures. -/
theorem layer_plain_summary_count_composition_sum [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool) :
    layerPlainSummaryCellFutureSum cones frees layers plan selected summary old key =
      ((layerPlainCompositionRowsListing (layerPlainRawPopulation frees plan selected.val old)).elements.map
        (fun rows => (layerNumericPlainCompositionCoefficient summary
          (layerPlainRawPopulation frees plan selected.val old) rows : Int) *
          weightedTableLookup (layerPlainCountShiftedTable cones layers
            (layerPlainRawCountSuccessor frees plan selected old summary
              (numericPopulationRowsMatrix (layerPlainRawPopulation frees plan selected.val old)
                layerOutgoingCellClasses rows))
            (layerPlainKeyShift (layerTrackedPlainKey frees old)
              (summary.direct, layerNumericPlainRawReturnIncrement (fun source cell => ((rows source).val cell).val),
                layerDegreePositiveBit summary.returnDirect))) key)).sum := by
  rw [layer_plain_summary_composition_future_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  by_cases nonzero : layerNumericPlainCompositionCoefficient summary
      (layerPlainRawPopulation frees plan selected.val old) rows ≠ 0
  · have supported : layerPlainRawMatrixWeight frees plan selected.val old summary
        (numericPopulationRowsMatrix (layerPlainRawPopulation frees plan selected.val old)
          layerOutgoingCellClasses rows) ≠ 0 := by
      change layerNumericPlainRawMatrixWeight summary (layerPlainRawPopulation frees plan selected.val old)
        (fun tag cell => ((rows tag).val cell).val) ≠ 0
      rw [← layer_numeric_plain_composition_coefficient_exact]
      exact nonzero
    rw [layer_plain_raw_count_future_lookup cones frees layers plan selected old summary key _ supported]
    rfl
  · have zero : layerNumericPlainCompositionCoefficient summary
        (layerPlainRawPopulation frees plan selected.val old) rows = 0 :=
      Classical.byContradiction (fun different => nonzero different)
    rw [zero, Int.natCast_zero, Int.zero_mul, Int.zero_mul]

end ReducibleFlow.Formal

