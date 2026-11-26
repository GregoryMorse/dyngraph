module
public import LayerNumericSourceCells

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

/-- A specific row-ordered allocation, not a fiber-choice representative. -/
noncomputable def layerPlainCanonicalMatrixCells [DecidableEq F]
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (old : LayerTrackedValues F) (matrix : LayerPlainClassMatrix frees plan selected old) : F → Bool × Bool :=
  fiberColorPopulationCanonicalValues frees (layerCurrentPlainClassTag plan selected old)
    (fun _ => Bool × Bool) (fun _ => layerOutgoingCellClasses) (fun _ => (false, false)) matrix

theorem layer_plain_canonical_matrix_at_realized [DecidableEq F]
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (old : LayerTrackedValues F) (cells : F → Bool × Bool) :
    layerPlainClassMatrix frees plan selected old
      (layerPlainCanonicalMatrixCells frees plan selected old (layerPlainClassMatrix frees plan selected old cells)) =
      layerPlainClassMatrix frees plan selected old cells :=
  fiber_color_population_canonical_at_realized frees (layerCurrentPlainClassTag plan selected old)
    (fun _ => Bool × Bool) (fun _ => layerOutgoingCellClasses) (fun _ => (false, false)) cells

theorem layer_plain_summary_class_values_match (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (first second : F → Bool × Bool)
    (same : layerPlainClassMatrix frees plan selected old first = layerPlainClassMatrix frees plan selected old second) :
    LayerPlainValuesMatch frees frees (layerPlainClassMatrixLabels frees plan selected old first second same)
      (layerPlainSummaryValues summary old first) (layerPlainSummaryValues summary old second) where
  direct := rfl
  returnDirect := rfl
  returnIndegree := by
    change (frees.elements.map (fun f => old.returnShots f + bitValue (second f).snd)).sum =
      (frees.elements.map (fun f => old.returnShots f + bitValue (first f).snd)).sum
    rw [sum_map_add_weights, sum_map_add_weights]
    apply congrArg (fun n => (frees.elements.map old.returnShots).sum + n)
    exact (weighted_sum_relabel frees frees (layerPlainClassMatrixLabels frees plan selected old first second same)
      (fun f => bitValue (first f).snd) (fun f => bitValue (second f).snd)
      (fun f => (congrArg (fun cell => bitValue cell.snd)
        (layer_plain_class_labels_cell frees plan selected old first second same f)).symm)).symm
  positive := by
    intro f
    change layerDegreePositiveBit (bitValue (second _).fst) = layerDegreePositiveBit (bitValue (first f).fst)
    rw [layer_plain_class_labels_cell frees plan selected old first second same f]

/-- Matrix invariance also holds for every numerical six-field summary,
including packets with zero weight. No feasible-regime witness is needed. -/
theorem layer_plain_summary_class_matrix_future (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (first second : F → Bool × Bool)
    (same : layerPlainClassMatrix frees plan selected.val old first = layerPlainClassMatrix frees plan selected.val old second)
    (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerPlainSummaryValues summary old first) key =
      layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerPlainSummaryValues summary old second) key :=
  layer_plain_future_table_transport cones frees frees _ layers _ _
    (layer_plain_class_labels_successor frees plan selected old first second same) _ _
    (layer_plain_summary_class_values_match frees plan selected.val old summary first second same) key

noncomputable def layerPlainCanonicalMatrixFuture [DecidableEq F]
    (cones : FiniteListing C) (frees : FiniteListing F) (layers : Nat)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (matrix : LayerPlainClassMatrix frees plan selected.val old) : Int :=
  layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
    (layerPlainSummaryValues summary old (layerPlainCanonicalMatrixCells frees plan selected.val old matrix)) key

theorem layer_plain_canonical_matrix_future_at_realized [DecidableEq F]
    (cones : FiniteListing C) (frees : FiniteListing F) (layers : Nat)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool) (cells : F → Bool × Bool) :
    layerPlainCanonicalMatrixFuture cones frees layers plan selected old summary key
      (layerPlainClassMatrix frees plan selected.val old cells) =
      layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerPlainSummaryValues summary old cells) key :=
  layer_plain_summary_class_matrix_future cones frees layers plan selected old summary _ cells
    (layer_plain_canonical_matrix_at_realized frees plan selected.val old cells) key

theorem layer_plain_summary_cells_matrix_weighted_sum (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (value : LayerPlainClassMatrix frees plan selected old → Int) :
    ((generalPiListing frees (fun _ => layerOutgoingCellClasses)).elements.map (fun cells =>
      (frees.elements.map (fun f =>
        (layerNumericPlainCellCoefficient (layerPlainSummarySourceData plan summary f).fst
          (layerDegreePositiveBit (old.degree f)) (layerPlainSummarySourceData plan summary f).snd (cells f) : Int))).prod *
        value (layerPlainClassMatrix frees plan selected old cells))).sum =
      ((layerPlainClassMatrixListing frees plan selected old).elements.map (fun matrix =>
        (layerPlainSummaryMatrixCoefficient frees plan selected old summary matrix : Int) * value matrix)).sum := by
  have left := congrArg List.sum (List.map_congr_left
    (l := (generalPiListing frees (fun _ => layerOutgoingCellClasses)).elements) (fun cells _ =>
      congrArg (fun weight => weight * value (layerPlainClassMatrix frees plan selected old cells))
        (congrArg List.prod (List.map_congr_left (l := frees.elements) (fun f _ =>
          congrArg (fun n : Nat => (n : Int))
            (layer_numeric_plain_class_cell_actual plan selected old summary f (cells f)).symm)))))
  have grouped := fiber_color_population_matrix_weighted_sum frees
    (layerCurrentPlainClassListing frees plan selected old) (layerCurrentPlainClassTag plan selected old)
    (fun _ => Bool × Bool) (fun _ => layerOutgoingCellClasses)
    (fun classIndex => layerNumericPlainClassCellCoefficient summary classIndex.val) value
  refine left.trans (grouped.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro matrix _
  rw [layer_plain_summary_matrix_coefficient_fiber]

noncomputable def layerPlainCanonicalMatrixSum [DecidableEq F]
    (cones : FiniteListing C) (frees : FiniteListing F) (layers : Nat)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool) : Int :=
  ((layerPlainClassMatrixListing frees plan selected.val old).elements.map (fun matrix =>
    (layerPlainSummaryMatrixCoefficient frees plan selected.val old summary matrix : Int) *
      layerPlainCanonicalMatrixFuture cones frees layers plan selected old summary key matrix)).sum

/-- Every source-cell continuation is replaced by exact numerical row
coefficients and the explicitly allocated matrix continuation. -/
theorem layer_plain_summary_canonical_matrix_sum [DecidableEq F]
    (cones : FiniteListing C) (frees : FiniteListing F) (layers : Nat)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool) :
    layerPlainSummaryCellFutureSum cones frees layers plan selected summary old key =
      layerPlainCanonicalMatrixSum cones frees layers plan selected old summary key := by
  have grouped := layer_plain_summary_cells_matrix_weighted_sum frees plan selected.val old summary
    (layerPlainCanonicalMatrixFuture cones frees layers plan selected old summary key)
  unfold layerPlainCanonicalMatrixSum
  rw [← grouped]
  unfold layerPlainSummaryCellFutureSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro cells _
  rw [layer_plain_canonical_matrix_future_at_realized]

end ReducibleFlow.Formal


