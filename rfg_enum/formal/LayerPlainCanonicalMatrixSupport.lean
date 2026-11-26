module
public import LayerPlainCanonicalMatrixContinuation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

theorem layer_plain_numeric_matrix_row_totals (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (matrix : LayerPlainClassMatrix frees plan selected old)
    (supported : layerPlainSummaryMatrixCoefficient frees plan selected old summary matrix ≠ 0)
    (classIndex : LayerCurrentPlainClass plan selected old) :
    (layerOutgoingCellClasses.elements.map (fun cell => (matrix classIndex cell).val)).sum =
      (tagFiberListing frees (layerCurrentPlainClassTag plan selected old) classIndex).elements.length := by
  classical
  apply Classical.byContradiction
  intro wrong
  have zero := layer_numeric_plain_row_wrong_total summary classIndex.val
    (tagFiberListing frees (layerCurrentPlainClassTag plan selected old) classIndex).elements.length
    (fun cell => (matrix classIndex cell).val) wrong
  apply supported
  unfold layerPlainSummaryMatrixCoefficient
  apply list_product_zero_member
  exact List.mem_map.mpr ⟨classIndex, (layerCurrentPlainClassListing frees plan selected old).complete classIndex, zero⟩

theorem layer_plain_canonical_matrix_supported [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (matrix : LayerPlainClassMatrix frees plan selected old)
    (supported : layerPlainSummaryMatrixCoefficient frees plan selected old summary matrix ≠ 0) :
    layerPlainClassMatrix frees plan selected old (layerPlainCanonicalMatrixCells frees plan selected old matrix) =
      matrix :=
  fiber_color_population_canonical_matrix frees (layerCurrentPlainClassTag plan selected old)
    (fun _ => Bool × Bool) (fun _ => layerOutgoingCellClasses) (fun _ => (false, false)) matrix
    (layer_plain_numeric_matrix_row_totals frees plan selected old summary matrix supported)

theorem layer_plain_summary_matrix_population_actual (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (cells : F → Bool × Bool) (tag : (LayerPlacementCohort × Bool) × Bool) :
    (tagFiberListing frees (layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
      (fun f => layerDegreePositiveBit ((layerPlainSummaryValues summary old cells).degree f))) tag).elements.length =
      layerPlainMatrixPopulation frees plan selected.val old (layerPlainClassMatrix frees plan selected.val old cells) tag :=
  layer_plain_matrix_population_actual cones frees plan selected (fun _ => .first) old cells tag

theorem layer_plain_summary_matrix_return_indegree (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (cells : F → Bool × Bool) :
    layerTrackedReturnIndegree frees (layerPlainSummaryValues summary old cells) =
      layerTrackedReturnIndegree frees old +
        layerPlainMatrixReturnIncrement frees plan selected old (layerPlainClassMatrix frees plan selected old cells) := by
  change (frees.elements.map (fun f => old.returnShots f + bitValue (cells f).snd)).sum = _
  rw [sum_map_add_weights]
  exact congrArg (fun n => (frees.elements.map old.returnShots).sum + n)
    (layer_plain_matrix_return_increment_actual frees plan selected old cells)

/-- Distinct numerical matrices with equal merged successor populations
and equal return increments have the same complete plain continuation. -/
theorem layer_plain_summary_population_future_tables (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (first second : F → Bool × Bool)
    (populations : ∀ tag, layerPlainMatrixPopulation frees plan selected.val old
      (layerPlainClassMatrix frees plan selected.val old first) tag =
      layerPlainMatrixPopulation frees plan selected.val old (layerPlainClassMatrix frees plan selected.val old second) tag)
    (returnIncrement : layerPlainMatrixReturnIncrement frees plan selected.val old
      (layerPlainClassMatrix frees plan selected.val old second) =
      layerPlainMatrixReturnIncrement frees plan selected.val old (layerPlainClassMatrix frees plan selected.val old first))
    (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerPlainSummaryValues summary old first) key =
      layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerPlainSummaryValues summary old second) key := by
  let labels := layerPlainValuePopulationLabels frees frees
    (layerSelectionSuccessor plan selected) (layerSelectionSuccessor plan selected)
    (layerPlainSummaryValues summary old first) (layerPlainSummaryValues summary old second)
    (fun _ => rfl) (fun _ => rfl) Iff.rfl rfl rfl (by
      rw [layer_plain_summary_matrix_return_indegree, layer_plain_summary_matrix_return_indegree, returnIncrement]) (by
      intro tag
      rw [layer_plain_summary_matrix_population_actual cones, layer_plain_summary_matrix_population_actual cones]
      exact populations tag)
  exact layer_plain_future_table_transport cones frees frees labels.val layers _ _ labels.property.1
    _ _ labels.property.2 key

theorem layer_plain_supported_canonical_population_future [DecidableEq F]
    (cones : FiniteListing C) (frees : FiniteListing F) (layers : Nat)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (first second : LayerPlainClassMatrix frees plan selected.val old)
    (firstSupported : layerPlainSummaryMatrixCoefficient frees plan selected.val old summary first ≠ 0)
    (secondSupported : layerPlainSummaryMatrixCoefficient frees plan selected.val old summary second ≠ 0)
    (populations : ∀ tag, layerPlainMatrixPopulation frees plan selected.val old first tag =
      layerPlainMatrixPopulation frees plan selected.val old second tag)
    (returnIncrement : layerPlainMatrixReturnIncrement frees plan selected.val old second =
      layerPlainMatrixReturnIncrement frees plan selected.val old first) :
    layerPlainCanonicalMatrixFuture cones frees layers plan selected old summary key first =
      layerPlainCanonicalMatrixFuture cones frees layers plan selected old summary key second := by
  apply layer_plain_summary_population_future_tables
  · intro tag
    rw [layer_plain_canonical_matrix_supported frees plan selected.val old summary first firstSupported,
      layer_plain_canonical_matrix_supported frees plan selected.val old summary second secondSupported]
    exact populations tag
  · rw [layer_plain_canonical_matrix_supported frees plan selected.val old summary first firstSupported,
      layer_plain_canonical_matrix_supported frees plan selected.val old summary second secondSupported]
    exact returnIncrement

end ReducibleFlow.Formal

