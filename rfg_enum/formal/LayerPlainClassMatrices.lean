module
public import LayerCurrentPlainCells
public import LayerCurrentSourceCohorts
public import FiniteImageWeightedGrouping
public import FiberColorPopulationRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- Plain old classes forget exact past degree and per-source return
counts; the total return-indegree remains in the separate table key. -/
noncomputable def layerCurrentPlainClass (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (f : F) :
    (LayerPlacementCohort × Bool) × (Bool × Bool) :=
  (layerFreeCohortTag plan f, (layerDegreePositiveBit (old.degree f), decide (selected (.inr f))))

abbrev LayerCurrentPlainClass (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) :=
  FiniteTagImage (layerCurrentPlainClass plan selected old)

noncomputable def layerCurrentPlainClassTag (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (f : F) :
    LayerCurrentPlainClass plan selected old :=
  finiteTagImageTag (layerCurrentPlainClass plan selected old) f

noncomputable def layerCurrentPlainClassListing (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F) :
    FiniteListing (LayerCurrentPlainClass plan selected old) :=
  finiteTagImageListing frees (layerCurrentPlainClass plan selected old)

noncomputable def layerCurrentPlainClassSample (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (classIndex : LayerCurrentPlainClass plan selected old) : F := Classical.choose classIndex.property

theorem layer_current_plain_class_sample (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (classIndex : LayerCurrentPlainClass plan selected old) :
    layerCurrentPlainClass plan selected old (layerCurrentPlainClassSample plan selected old classIndex) =
      classIndex.val := Classical.choose_spec classIndex.property

theorem layer_current_plain_class_cell_coefficient (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (f g : F)
    (same : layerCurrentPlainClass plan selected old f = layerCurrentPlainClass plan selected old g)
    (cell : Bool × Bool) :
    layerCurrentPlainCellCoefficient cones frees plan selected regimes old g cell =
      layerCurrentPlainCellCoefficient cones frees plan selected regimes old f cell := by
  have cohort := congrArg Prod.fst same
  have positive := congrArg (fun tag => tag.snd.fst) same
  change layerDegreePositiveBit (old.degree f) = layerDegreePositiveBit (old.degree g) at positive
  unfold layerCurrentPlainCellCoefficient layerOutgoingCellCoefficient
  rw [← layer_current_source_normal_cohort cones frees plan selected regimes f g cohort,
    ← layer_current_source_return_cohort plan selected regimes f g cohort]
  change (if cell.snd = true → singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f) = true then
    (if layerDegreePositiveBit (old.degree g) then (if cell.fst then _ else 0)
      else (if cell.fst then _ else 1)) else 0) = _
  rw [← positive]

abbrev LayerPlainClassMatrix (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) :=
  FiberColorPopulationMatrix frees (layerCurrentPlainClassTag plan selected old) (fun _ => Bool × Bool)

noncomputable def layerPlainClassMatrix (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (cells : F → Bool × Bool) :
    LayerPlainClassMatrix frees plan selected old :=
  fiberColorPopulationMatrix frees (layerCurrentPlainClassTag plan selected old) (fun _ => Bool × Bool) cells

noncomputable def layerPlainClassMatrixListing (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) :
    FiniteListing (LayerPlainClassMatrix frees plan selected old) :=
  fiberColorPopulationMatrixListing frees (layerCurrentPlainClassListing frees plan selected old)
    (layerCurrentPlainClassTag plan selected old) (fun _ => Bool × Bool) (fun _ => layerOutgoingCellClasses)

noncomputable def layerPlainClassCellCoefficient (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (old : LayerTrackedValues F)
    (classIndex : LayerCurrentPlainClass plan selected old) (cell : Bool × Bool) : Nat :=
  layerCurrentPlainCellCoefficient cones frees plan selected regimes old
    (layerCurrentPlainClassSample plan selected old classIndex) cell

theorem layer_plain_class_cell_coefficient_actual (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (old : LayerTrackedValues F)
    (f : F) (cell : Bool × Bool) :
    layerPlainClassCellCoefficient cones frees plan selected regimes old
      (layerCurrentPlainClassTag plan selected old f) cell =
      layerCurrentPlainCellCoefficient cones frees plan selected regimes old f cell :=
  layer_current_plain_class_cell_coefficient cones frees plan selected regimes old f
    (layerCurrentPlainClassSample plan selected old (layerCurrentPlainClassTag plan selected old f))
    (layer_current_plain_class_sample plan selected old (layerCurrentPlainClassTag plan selected old f)).symm cell

noncomputable def layerPlainClassMatrixCoefficient (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (old : LayerTrackedValues F)
    (matrix : LayerPlainClassMatrix frees plan selected old) : Nat :=
  fiberColorPopulationMatrixCoefficient frees (layerCurrentPlainClassListing frees plan selected old)
    (layerCurrentPlainClassTag plan selected old) (fun _ => Bool × Bool) (fun _ => layerOutgoingCellClasses)
    (layerPlainClassCellCoefficient cones frees plan selected regimes old) matrix

/-- Each Boolean old class contributes exactly its multinomial times
the product of the displayed 1, 2^T-1 and 2^T cell powers. -/
theorem layer_plain_class_matrix_weighted_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (old : LayerTrackedValues F)
    (value : LayerPlainClassMatrix frees plan selected old → Int) :
    ((generalPiListing frees (fun _ => layerOutgoingCellClasses)).elements.map (fun cells =>
      (frees.elements.map (fun f =>
        (layerCurrentPlainCellCoefficient cones frees plan selected regimes old f (cells f) : Int))).prod *
          value (layerPlainClassMatrix frees plan selected old cells))).sum =
      ((layerPlainClassMatrixListing frees plan selected old).elements.map (fun matrix =>
        (layerPlainClassMatrixCoefficient cones frees plan selected regimes old matrix : Int) * value matrix)).sum := by
  have classWeights := congrArg List.sum (List.map_congr_left
    (l := (generalPiListing frees (fun _ => layerOutgoingCellClasses)).elements) (fun cells _ =>
      congrArg (fun weight => weight * value (layerPlainClassMatrix frees plan selected old cells))
        (congrArg List.prod (List.map_congr_left (l := frees.elements) (fun f _ =>
          congrArg (fun n : Nat => (n : Int))
            (layer_plain_class_cell_coefficient_actual cones frees plan selected regimes old f (cells f)).symm)))))
  exact classWeights.trans (fiber_color_population_matrix_weighted_sum frees
    (layerCurrentPlainClassListing frees plan selected old) (layerCurrentPlainClassTag plan selected old)
    (fun _ => Bool × Bool) (fun _ => layerOutgoingCellClasses)
    (layerPlainClassCellCoefficient cones frees plan selected regimes old) value)

noncomputable def layerPlainClassMatrixLabels (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (first second : F → Bool × Bool)
    (same : layerPlainClassMatrix frees plan selected old first = layerPlainClassMatrix frees plan selected old second) :
    LabelIso F F :=
  (fiberColorPopulationLabels frees (layerCurrentPlainClassTag plan selected old) (fun _ => Bool × Bool)
    first second same).val

theorem layer_plain_class_labels_old (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (first second : F → Bool × Bool)
    (same : layerPlainClassMatrix frees plan selected old first = layerPlainClassMatrix frees plan selected old second)
    (f : F) :
    layerCurrentPlainClass plan selected old
      ((layerPlainClassMatrixLabels frees plan selected old first second same).forward f) =
      layerCurrentPlainClass plan selected old f :=
  congrArg Subtype.val ((fiberColorPopulationLabels frees (layerCurrentPlainClassTag plan selected old)
    (fun _ => Bool × Bool) first second same).property f)

theorem layer_plain_class_labels_cell (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (first second : F → Bool × Bool)
    (same : layerPlainClassMatrix frees plan selected old first = layerPlainClassMatrix frees plan selected old second)
    (f : F) :
    second ((layerPlainClassMatrixLabels frees plan selected old first second same).forward f) = first f :=
  fiber_color_population_labels_observation frees (layerCurrentPlainClassTag plan selected old)
    (fun _ => Bool × Bool) first second same (fun _ cell => cell) f

theorem layer_plain_class_labels_state (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (first second : F → Bool × Bool)
    (same : layerPlainClassMatrix frees plan selected old first = layerPlainClassMatrix frees plan selected old second) :
    LayerCohortStateMatch (layerPlainClassMatrixLabels frees plan selected old first second same) plan plan where
  focus := fun _ => rfl
  cohorts := by
    intro node
    cases node with
    | inl _ => rfl
    | inr f =>
      exact congrArg (fun tag => tag.fst.fst)
        (layer_plain_class_labels_old frees plan selected old first second same f)
  returnNode := by
    intro f
    have bit := congrArg (fun tag => tag.fst.snd)
      (layer_plain_class_labels_old frees plan selected old first second same f)
    change decide (plan.ret = some
      ((layerPlainClassMatrixLabels frees plan selected old first second same).forward f)) =
      decide (plan.ret = some f) at bit
    constructor
    · intro hit
      exact of_decide_eq_true (bit.symm.trans (decide_eq_true hit))
    · intro hit
      exact of_decide_eq_true (bit.trans (decide_eq_true hit))
  firstLayer := Iff.rfl

theorem layer_plain_class_labels_selected (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (first second : F → Bool × Bool)
    (same : layerPlainClassMatrix frees plan selected old first = layerPlainClassMatrix frees plan selected old second)
    (node : Sum C F) :
    selected ((layerFreeNodeLabels (layerPlainClassMatrixLabels frees plan selected old first second same)).forward node) ↔
      selected node := by
  cases node with
  | inl _ => exact Iff.rfl
  | inr f =>
    have bit := congrArg (fun tag => tag.snd.snd)
      (layer_plain_class_labels_old frees plan selected old first second same f)
    change decide (selected (.inr
      ((layerPlainClassMatrixLabels frees plan selected old first second same).forward f))) =
      decide (selected (.inr f)) at bit
    constructor
    · intro hit
      exact of_decide_eq_true (bit.symm.trans (decide_eq_true hit))
    · intro hit
      exact of_decide_eq_true (bit.trans (decide_eq_true hit))

theorem layer_plain_class_labels_successor (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (old : LayerTrackedValues F) (first second : F → Bool × Bool)
    (same : layerPlainClassMatrix frees plan selected.val old first = layerPlainClassMatrix frees plan selected.val old second) :
    LayerCohortStateMatch (layerPlainClassMatrixLabels frees plan selected.val old first second same)
      (layerSelectionSuccessor plan selected) (layerSelectionSuccessor plan selected) :=
  layer_cohort_state_next _ plan plan (layer_plain_class_labels_state frees plan selected.val old first second same)
    selected.val selected.val (layer_plain_class_labels_selected frees plan selected.val old first second same)
    selected.property.1 selected.property.1 selected.property.2.1 selected.property.2.1

theorem layer_plain_class_values_match (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime) (old : LayerTrackedValues F)
    (first second : F → Bool × Bool)
    (same : layerPlainClassMatrix frees plan selected.val old first = layerPlainClassMatrix frees plan selected.val old second) :
    LayerPlainValuesMatch frees frees (layerPlainClassMatrixLabels frees plan selected.val old first second same)
      (layerCurrentPlainValues cones frees plan selected regimes old first)
      (layerCurrentPlainValues cones frees plan selected regimes old second) where
  direct := rfl
  returnDirect := rfl
  returnIndegree := by
    change (frees.elements.map (fun f => old.returnShots f + bitValue (second f).snd)).sum =
      (frees.elements.map (fun f => old.returnShots f + bitValue (first f).snd)).sum
    rw [sum_map_add_weights, sum_map_add_weights]
    apply congrArg (fun n => (frees.elements.map old.returnShots).sum + n)
    exact (weighted_sum_relabel frees frees (layerPlainClassMatrixLabels frees plan selected.val old first second same)
      (fun f => bitValue (first f).snd) (fun f => bitValue (second f).snd)
      (fun f => (congrArg (fun cell => bitValue cell.snd)
        (layer_plain_class_labels_cell frees plan selected.val old first second same f)).symm)).symm
  positive := by
    intro f
    change layerDegreePositiveBit (bitValue (second _).fst) = layerDegreePositiveBit (bitValue (first f).fst)
    rw [layer_plain_class_labels_cell frees plan selected.val old first second same f]

/-- Equal Boolean class matrices preserve all actual plain future
tables, even when old return shots differ between individual labels. -/
theorem layer_plain_class_matrix_future (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime) (old : LayerTrackedValues F)
    (first second : F → Bool × Bool)
    (same : layerPlainClassMatrix frees plan selected.val old first = layerPlainClassMatrix frees plan selected.val old second)
    (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerCurrentPlainValues cones frees plan selected regimes old first) key =
      layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerCurrentPlainValues cones frees plan selected regimes old second) key :=
  layer_plain_future_table_transport cones frees frees _ layers _ _
    (layer_plain_class_labels_successor frees plan selected old first second same) _ _
    (layer_plain_class_values_match cones frees plan selected regimes old first second same) key

end ReducibleFlow.Formal

