module
public import LayerPlainRawMatrices

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def layerPlainRawMatrixLabels (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (first second : F → Bool × Bool)
    (same : layerPlainRawMatrix frees plan selected old first = layerPlainRawMatrix frees plan selected old second) :
    LabelIso F F :=
  (fiberColorPopulationLabels frees (layerCurrentPlainClass plan selected old) (fun _ => Bool × Bool)
    first second same).val

theorem layer_plain_raw_matrix_labels_old (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (first second : F → Bool × Bool)
    (same : layerPlainRawMatrix frees plan selected old first = layerPlainRawMatrix frees plan selected old second)
    (f : F) :
    layerCurrentPlainClass plan selected old
      ((layerPlainRawMatrixLabels frees plan selected old first second same).forward f) =
      layerCurrentPlainClass plan selected old f :=
  (fiberColorPopulationLabels frees (layerCurrentPlainClass plan selected old) (fun _ => Bool × Bool)
    first second same).property f

theorem layer_plain_raw_matrix_labels_cell (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (first second : F → Bool × Bool)
    (same : layerPlainRawMatrix frees plan selected old first = layerPlainRawMatrix frees plan selected old second)
    (f : F) :
    second ((layerPlainRawMatrixLabels frees plan selected old first second same).forward f) = first f :=
  fiber_color_population_labels_observation frees (layerCurrentPlainClass plan selected old)
    (fun _ => Bool × Bool) first second same (fun _ cell => cell) f

theorem layer_plain_raw_matrix_labels_state (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (first second : F → Bool × Bool)
    (same : layerPlainRawMatrix frees plan selected old first = layerPlainRawMatrix frees plan selected old second) :
    LayerCohortStateMatch (layerPlainRawMatrixLabels frees plan selected old first second same) plan plan where
  focus := fun _ => rfl
  cohorts := by
    intro node
    cases node with
    | inl _ => rfl
    | inr f =>
      exact congrArg (fun tag => tag.fst.fst)
        (layer_plain_raw_matrix_labels_old frees plan selected old first second same f)
  returnNode := by
    intro f
    have bit := congrArg (fun tag => tag.fst.snd)
      (layer_plain_raw_matrix_labels_old frees plan selected old first second same f)
    change decide (plan.ret = some ((layerPlainRawMatrixLabels frees plan selected old first second same).forward f)) =
      decide (plan.ret = some f) at bit
    constructor
    · intro hit
      exact of_decide_eq_true (bit.symm.trans (decide_eq_true hit))
    · intro hit
      exact of_decide_eq_true (bit.trans (decide_eq_true hit))
  firstLayer := Iff.rfl

theorem layer_plain_raw_matrix_labels_selected (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (first second : F → Bool × Bool)
    (same : layerPlainRawMatrix frees plan selected old first = layerPlainRawMatrix frees plan selected old second)
    (node : Sum C F) :
    selected ((layerFreeNodeLabels (layerPlainRawMatrixLabels frees plan selected old first second same)).forward node) ↔
      selected node := by
  cases node with
  | inl _ => exact Iff.rfl
  | inr f =>
    have bit := congrArg (fun tag => tag.snd.snd)
      (layer_plain_raw_matrix_labels_old frees plan selected old first second same f)
    change decide (selected (.inr
      ((layerPlainRawMatrixLabels frees plan selected old first second same).forward f))) = decide (selected (.inr f)) at bit
    constructor
    · intro hit
      exact of_decide_eq_true (bit.symm.trans (decide_eq_true hit))
    · intro hit
      exact of_decide_eq_true (bit.trans (decide_eq_true hit))

theorem layer_plain_raw_matrix_labels_successor (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (old : LayerTrackedValues F) (first second : F → Bool × Bool)
    (same : layerPlainRawMatrix frees plan selected.val old first = layerPlainRawMatrix frees plan selected.val old second) :
    LayerCohortStateMatch (layerPlainRawMatrixLabels frees plan selected.val old first second same)
      (layerSelectionSuccessor plan selected) (layerSelectionSuccessor plan selected) :=
  layer_cohort_state_next _ plan plan (layer_plain_raw_matrix_labels_state frees plan selected.val old first second same)
    selected.val selected.val (layer_plain_raw_matrix_labels_selected frees plan selected.val old first second same)
    selected.property.1 selected.property.1 selected.property.2.1 selected.property.2.1

theorem layer_plain_raw_matrix_values_match (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary)
    (first second : F → Bool × Bool)
    (same : layerPlainRawMatrix frees plan selected old first = layerPlainRawMatrix frees plan selected old second) :
    LayerPlainValuesMatch frees frees (layerPlainRawMatrixLabels frees plan selected old first second same)
      (layerPlainSummaryValues summary old first) (layerPlainSummaryValues summary old second) where
  direct := rfl
  returnDirect := rfl
  returnIndegree := by
    change (frees.elements.map (fun f => old.returnShots f + bitValue (second f).snd)).sum =
      (frees.elements.map (fun f => old.returnShots f + bitValue (first f).snd)).sum
    rw [sum_map_add_weights, sum_map_add_weights]
    apply congrArg (fun n => (frees.elements.map old.returnShots).sum + n)
    exact (weighted_sum_relabel frees frees (layerPlainRawMatrixLabels frees plan selected old first second same)
      (fun f => bitValue (first f).snd) (fun f => bitValue (second f).snd)
      (fun f => (congrArg (fun cell => bitValue cell.snd)
        (layer_plain_raw_matrix_labels_cell frees plan selected old first second same f)).symm)).symm
  positive := by
    intro f
    change layerDegreePositiveBit (bitValue (second _).fst) = layerDegreePositiveBit (bitValue (first f).fst)
    rw [layer_plain_raw_matrix_labels_cell frees plan selected old first second same f]

theorem layer_plain_raw_matrix_future (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (first second : F → Bool × Bool)
    (same : layerPlainRawMatrix frees plan selected.val old first = layerPlainRawMatrix frees plan selected.val old second)
    (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerPlainSummaryValues summary old first) key =
      layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerPlainSummaryValues summary old second) key :=
  layer_plain_future_table_transport cones frees frees _ layers _ _
    (layer_plain_raw_matrix_labels_successor frees plan selected old first second same) _ _
    (layer_plain_raw_matrix_values_match frees plan selected.val old summary first second same) key

noncomputable def layerPlainRawCanonicalCells [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (matrix : LayerPlainRawMatrix frees plan selected old) : F → Bool × Bool :=
  fiberColorPopulationCanonicalValues frees (layerCurrentPlainClass plan selected old)
    (fun _ => Bool × Bool) (fun _ => layerOutgoingCellClasses) (fun _ => (false, false)) matrix

theorem layer_plain_raw_canonical_at_realized [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F) (cells : F → Bool × Bool) :
    layerPlainRawMatrix frees plan selected old
      (layerPlainRawCanonicalCells frees plan selected old (layerPlainRawMatrix frees plan selected old cells)) =
      layerPlainRawMatrix frees plan selected old cells :=
  fiber_color_population_canonical_at_realized frees (layerCurrentPlainClass plan selected old)
    (fun _ => Bool × Bool) (fun _ => layerOutgoingCellClasses) (fun _ => (false, false)) cells

theorem layer_plain_raw_canonical_supported [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (matrix : LayerPlainRawMatrix frees plan selected old)
    (supported : layerPlainRawMatrixWeight frees plan selected old summary matrix ≠ 0) :
    layerPlainRawMatrix frees plan selected old (layerPlainRawCanonicalCells frees plan selected old matrix) = matrix :=
  fiber_color_population_canonical_matrix frees (layerCurrentPlainClass plan selected old)
    (fun _ => Bool × Bool) (fun _ => layerOutgoingCellClasses) (fun _ => (false, false)) matrix
    (layer_plain_raw_matrix_supported_rows frees plan selected old summary matrix supported)

noncomputable def layerPlainRawCanonicalFuture [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (matrix : LayerPlainRawMatrix frees plan selected.val old) : Int :=
  layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
    (layerPlainSummaryValues summary old (layerPlainRawCanonicalCells frees plan selected.val old matrix)) key

theorem layer_plain_raw_canonical_future_at_realized [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool) (cells : F → Bool × Bool) :
    layerPlainRawCanonicalFuture cones frees layers plan selected old summary key
      (layerPlainRawMatrix frees plan selected.val old cells) =
      layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerPlainSummaryValues summary old cells) key :=
  layer_plain_raw_matrix_future cones frees layers plan selected old summary _ cells
    (layer_plain_raw_canonical_at_realized frees plan selected.val old cells) key

noncomputable def layerPlainRawCanonicalSum [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool) : Int :=
  ((layerPlainRawMatrixListing frees plan selected.val old).elements.map (fun matrix =>
    (layerPlainRawMatrixWeight frees plan selected.val old summary matrix : Int) *
      layerPlainRawCanonicalFuture cones frees layers plan selected old summary key matrix)).sum

theorem layer_plain_raw_canonical_sum [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool) :
    layerPlainSummaryCellFutureSum cones frees layers plan selected summary old key =
      layerPlainRawCanonicalSum cones frees layers plan selected old summary key := by
  have grouped := layer_plain_raw_matrix_weighted_sum frees plan selected.val old summary
    (layerPlainRawCanonicalFuture cones frees layers plan selected old summary key)
  unfold layerPlainRawCanonicalSum
  rw [← grouped]
  unfold layerPlainSummaryCellFutureSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro cells _
  rw [layer_plain_raw_canonical_future_at_realized]

end ReducibleFlow.Formal

