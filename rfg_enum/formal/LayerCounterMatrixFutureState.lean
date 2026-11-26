module
public import LayerCounterDegreeMatrices
public import FiberColorPopulationRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def layerCurrentCounterChoices (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected regimes f) :
    ∀ f, LayerCurrentCounterCell cones frees plan selected old regimes (layerCurrentCounterTag plan selected old f) :=
  fun f => (layerCurrentCounterCellLabels cones frees plan selected old regimes f).forward (cells f)

noncomputable def layerCounterDegreeLabels (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (first second : ∀ f, LayerCurrentDegreeCell cones frees plan selected regimes f)
    (same : layerCounterDegreeMatrix cones frees plan selected old regimes first =
      layerCounterDegreeMatrix cones frees plan selected old regimes second) : LabelIso F F :=
  (fiberColorPopulationLabels frees (layerCurrentCounterTag plan selected old)
    (LayerCurrentCounterCell cones frees plan selected old regimes)
    (layerCurrentCounterChoices cones frees plan selected old regimes first)
    (layerCurrentCounterChoices cones frees plan selected old regimes second) same).val

theorem layer_counter_degree_labels_old_class (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (first second : ∀ f, LayerCurrentDegreeCell cones frees plan selected regimes f)
    (same : layerCounterDegreeMatrix cones frees plan selected old regimes first =
      layerCounterDegreeMatrix cones frees plan selected old regimes second) (f : F) :
    layerCurrentCounterClass plan selected old
      ((layerCounterDegreeLabels cones frees plan selected old regimes first second same).forward f) =
      layerCurrentCounterClass plan selected old f :=
  congrArg Subtype.val ((fiberColorPopulationLabels frees (layerCurrentCounterTag plan selected old)
    (LayerCurrentCounterCell cones frees plan selected old regimes)
    (layerCurrentCounterChoices cones frees plan selected old regimes first)
    (layerCurrentCounterChoices cones frees plan selected old regimes second) same).property f)

theorem layer_counter_degree_labels_new_cell (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (first second : ∀ f, LayerCurrentDegreeCell cones frees plan selected regimes f)
    (same : layerCounterDegreeMatrix cones frees plan selected old regimes first =
      layerCounterDegreeMatrix cones frees plan selected old regimes second) (f : F) :
    ((second ((layerCounterDegreeLabels cones frees plan selected old regimes first second same).forward f)).fst.val,
      (second ((layerCounterDegreeLabels cones frees plan selected old regimes first second same).forward f)).snd) =
      ((first f).fst.val, (first f).snd) := by
  exact fiber_color_population_labels_observation frees (layerCurrentCounterTag plan selected old)
    (LayerCurrentCounterCell cones frees plan selected old regimes)
    (layerCurrentCounterChoices cones frees plan selected old regimes first)
    (layerCurrentCounterChoices cones frees plan selected old regimes second) same
    (fun _ cell => (cell.fst.val, cell.snd)) f

theorem layer_counter_degree_labels_state (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (first second : ∀ f, LayerCurrentDegreeCell cones frees plan selected regimes f)
    (same : layerCounterDegreeMatrix cones frees plan selected old regimes first =
      layerCounterDegreeMatrix cones frees plan selected old regimes second) :
    LayerCohortStateMatch (layerCounterDegreeLabels cones frees plan selected old regimes first second same)
      plan plan where
  focus := fun _ => rfl
  cohorts := by
    intro node
    cases node with
    | inl _ => rfl
    | inr f =>
      exact congrArg (fun tag => tag.fst.fst)
        (layer_counter_degree_labels_old_class cones frees plan selected old regimes first second same f)
  returnNode := by
    intro f
    have bit := congrArg (fun tag => tag.fst.snd)
      (layer_counter_degree_labels_old_class cones frees plan selected old regimes first second same f)
    change decide (plan.ret = some
      ((layerCounterDegreeLabels cones frees plan selected old regimes first second same).forward f)) =
      decide (plan.ret = some f) at bit
    constructor
    · intro hit
      exact of_decide_eq_true (bit.symm.trans (decide_eq_true hit))
    · intro hit
      exact of_decide_eq_true (bit.trans (decide_eq_true hit))
  firstLayer := Iff.rfl

theorem layer_counter_degree_labels_selected (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (first second : ∀ f, LayerCurrentDegreeCell cones frees plan selected regimes f)
    (same : layerCounterDegreeMatrix cones frees plan selected old regimes first =
      layerCounterDegreeMatrix cones frees plan selected old regimes second) (node : Sum C F) :
    selected ((layerFreeNodeLabels
      (layerCounterDegreeLabels cones frees plan selected old regimes first second same)).forward node) ↔
      selected node := by
  cases node with
  | inl _ => exact Iff.rfl
  | inr f =>
    have bit := congrArg (fun tag => tag.snd.snd)
      (layer_counter_degree_labels_old_class cones frees plan selected old regimes first second same f)
    change decide (selected (.inr
      ((layerCounterDegreeLabels cones frees plan selected old regimes first second same).forward f))) =
      decide (selected (.inr f)) at bit
    constructor
    · intro hit
      exact of_decide_eq_true (bit.symm.trans (decide_eq_true hit))
    · intro hit
      exact of_decide_eq_true (bit.trans (decide_eq_true hit))

theorem layer_counter_degree_labels_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (first second : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (same : layerCounterDegreeMatrix cones frees plan selected.val old regimes first =
      layerCounterDegreeMatrix cones frees plan selected.val old regimes second) :
    LayerCohortStateMatch (layerCounterDegreeLabels cones frees plan selected.val old regimes first second same)
      (layerSelectionSuccessor plan selected) (layerSelectionSuccessor plan selected) :=
  layer_cohort_state_next _ plan plan
    (layer_counter_degree_labels_state cones frees plan selected.val old regimes first second same)
    selected.val selected.val
    (layer_counter_degree_labels_selected cones frees plan selected.val old regimes first second same)
    selected.property.1 selected.property.1 selected.property.2.1 selected.property.2.1

theorem layer_counter_degree_values_match (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (first second : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (same : layerCounterDegreeMatrix cones frees plan selected.val old regimes first =
      layerCounterDegreeMatrix cones frees plan selected.val old regimes second) :
    LayerTrackedValuesMatch (layerCounterDegreeLabels cones frees plan selected.val old regimes first second same)
      (layerCurrentDegreeValues cones frees plan selected regimes old first)
      (layerCurrentDegreeValues cones frees plan selected regimes old second) where
  direct := rfl
  returnDirect := rfl
  degree := by
    intro f
    have oldDegree := congrArg (fun tag => tag.snd.fst.fst)
      (layer_counter_degree_labels_old_class cones frees plan selected.val old regimes first second same f)
    have newDegree := congrArg Prod.fst
      (layer_counter_degree_labels_new_cell cones frees plan selected.val old regimes first second same f)
    dsimp only [layerCurrentCounterClass] at oldDegree
    dsimp only at newDegree
    change old.degree _ + _ = old.degree f + _
    rw [oldDegree, newDegree]
  returnShots := by
    intro f
    have oldShots := congrArg (fun tag => tag.snd.fst.snd)
      (layer_counter_degree_labels_old_class cones frees plan selected.val old regimes first second same f)
    have newShots := congrArg Prod.snd
      (layer_counter_degree_labels_new_cell cones frees plan selected.val old regimes first second same f)
    dsimp only [layerCurrentCounterClass] at oldShots
    dsimp only at newShots
    change old.returnShots _ + bitValue _ = old.returnShots f + bitValue _
    rw [oldShots, newShots]

/-- Joint counter matrices suffice for the literal plain continuation.
The proof constructs the source bijection and transports the actual
successor plan, counters, terminal key, and every future path. -/
theorem layer_counter_matrix_plain_future (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (first second : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (same : layerCounterDegreeMatrix cones frees plan selected.val old regimes first =
      layerCounterDegreeMatrix cones frees plan selected.val old regimes second) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old first) key =
      layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerCurrentDegreeValues cones frees plan selected regimes old second) key :=
  layer_future_plain_table_transport cones frees frees _ layers _ _
    (layer_counter_degree_labels_successor cones frees plan selected old regimes first second same) _ _
    (layer_counter_degree_values_match cones frees plan selected old regimes first second same) key

theorem layer_counter_matrix_refined_future (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (first second : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (same : layerCounterDegreeMatrix cones frees plan selected.val old regimes first =
      layerCounterDegreeMatrix cones frees plan selected.val old regimes second)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old first) key histogram =
      layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerCurrentDegreeValues cones frees plan selected regimes old second) key histogram :=
  layer_future_refined_table_transport cones frees frees _ layers _ _
    (layer_counter_degree_labels_successor cones frees plan selected old regimes first second same) _ _
    (layer_counter_degree_values_match cones frees plan selected old regimes first second same) key histogram

end ReducibleFlow.Formal

