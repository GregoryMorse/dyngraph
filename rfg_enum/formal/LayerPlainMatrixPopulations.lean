module
public import LayerGlobalMatrixSuccessor
public import LayerCounterMatrixSupport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- Push a Boolean source-class cell to its literal merged successor class. -/
noncomputable def layerPlainMatrixSuccessorClass (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (classIndex : LayerCurrentPlainClass plan selected old) (cell : Bool × Bool) :
    (LayerPlacementCohort × Bool) × Bool :=
  ((if classIndex.val.snd.snd then .previous
      else if classIndex.val.fst.fst = .unplaced then .unplaced else .older,
    classIndex.val.fst.snd), cell.fst)

theorem layer_plain_matrix_successor_class_actual (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (cells : F → Bool × Bool) (f : F) :
    layerPlainMatrixSuccessorClass plan selected.val old
      (layerCurrentPlainClassTag plan selected.val old f) (cells f) =
      layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
        (fun g => layerDegreePositiveBit ((layerCurrentPlainValues cones frees plan selected regimes old cells).degree g)) f := by
  apply Prod.ext
  · apply Prod.ext
    · change (if decide (selected.val (.inr f)) then .previous
        else if layerPlacementCohort plan (.inr f) = .unplaced then .unplaced else .older) =
          layerPlacementCohort (layerPrefixNextPlan plan selected.val selected.property.1 selected.property.2.1) (.inr f)
      rw [layer_placement_cohort_next]
      by_cases chosen : selected.val (.inr f) <;> simp [chosen]
    · rfl
  · change (cells f).fst = layerDegreePositiveBit (bitValue (cells f).fst)
    cases (cells f).fst <;> rfl

/-- Finite count pushforward; no labeled successor representative is chosen. -/
noncomputable def layerPlainMatrixPopulation (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (matrix : LayerPlainClassMatrix frees plan selected old)
    (tag : (LayerPlacementCohort × Bool) × Bool) : Nat :=
  fiberPopulationObservationCount frees (layerCurrentPlainClassListing frees plan selected old)
    (layerCurrentPlainClassTag plan selected old) (fun _ => Bool × Bool)
    (fun _ => layerOutgoingCellClasses) matrix (layerPlainMatrixSuccessorClass plan selected old) tag

theorem layer_plain_matrix_population_actual (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (cells : F → Bool × Bool)
    (tag : (LayerPlacementCohort × Bool) × Bool) :
    (tagFiberListing frees (layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
      (fun f => layerDegreePositiveBit ((layerCurrentPlainValues cones frees plan selected regimes old cells).degree f)))
      tag).elements.length =
      layerPlainMatrixPopulation frees plan selected.val old (layerPlainClassMatrix frees plan selected.val old cells) tag := by
  have count := fiber_population_observation_count frees
    (layerCurrentPlainClassListing frees plan selected.val old) (layerCurrentPlainClassTag plan selected.val old)
    (fun _ => Bool × Bool) (fun _ => layerOutgoingCellClasses) cells
    (layerPlainMatrixSuccessorClass plan selected.val old) tag
  have observations : (fun f => layerPlainMatrixSuccessorClass plan selected.val old
      (layerCurrentPlainClassTag plan selected.val old f) (cells f)) =
      layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
        (fun f => layerDegreePositiveBit ((layerCurrentPlainValues cones frees plan selected regimes old cells).degree f)) := by
    funext f
    exact layer_plain_matrix_successor_class_actual cones frees plan selected regimes old cells f
  rw [observations] at count
  exact count

/-- The return-indegree increment is a sum of matrix counts, separate
from the positivity/cohort successor population. -/
noncomputable def layerPlainMatrixReturnIncrement (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (matrix : LayerPlainClassMatrix frees plan selected old) : Nat :=
  ((layerCurrentPlainClassListing frees plan selected old).elements.map (fun classIndex =>
    (layerOutgoingCellClasses.elements.map (fun cell => (matrix classIndex cell).val * bitValue cell.snd)).sum)).sum

theorem layer_plain_matrix_return_increment_actual (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (cells : F → Bool × Bool) :
    (frees.elements.map (fun f => bitValue (cells f).snd)).sum =
      layerPlainMatrixReturnIncrement frees plan selected old (layerPlainClassMatrix frees plan selected old cells) := by
  have grouped := fiber_function_weight_sum frees (layerCurrentPlainClassListing frees plan selected old)
    (layerCurrentPlainClassTag plan selected old) (fun _ => Bool × Bool) cells
    (fun _ cell => bitValue cell.snd)
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro classIndex _
  exact color_population_weighted_sum (tagFiberListing frees (layerCurrentPlainClassTag plan selected old) classIndex)
    layerOutgoingCellClasses (splitFiberFunction (layerCurrentPlainClassTag plan selected old) (fun _ => Bool × Bool) cells classIndex)
    (fun cell => bitValue cell.snd)

theorem layer_plain_matrix_return_indegree_actual (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (cells : F → Bool × Bool) :
    layerTrackedReturnIndegree frees (layerCurrentPlainValues cones frees plan selected regimes old cells) =
      layerTrackedReturnIndegree frees old +
        layerPlainMatrixReturnIncrement frees plan selected.val old (layerPlainClassMatrix frees plan selected.val old cells) := by
  change (frees.elements.map (fun f => old.returnShots f + bitValue (cells f).snd)).sum = _
  rw [sum_map_add_weights]
  exact congrArg (fun n => (frees.elements.map old.returnShots).sum + n)
    (layer_plain_matrix_return_increment_actual frees plan selected.val old cells)

/-- The complete future needs only computed merged Boolean populations
and the separately computed return increment, not the source-cell allocation. -/
theorem layer_plain_matrix_population_future_tables (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime) (old : LayerTrackedValues F)
    (first second : F → Bool × Bool)
    (populations : ∀ tag, layerPlainMatrixPopulation frees plan selected.val old
        (layerPlainClassMatrix frees plan selected.val old first) tag =
      layerPlainMatrixPopulation frees plan selected.val old
        (layerPlainClassMatrix frees plan selected.val old second) tag)
    (returnIncrement : layerPlainMatrixReturnIncrement frees plan selected.val old
        (layerPlainClassMatrix frees plan selected.val old second) =
      layerPlainMatrixReturnIncrement frees plan selected.val old
        (layerPlainClassMatrix frees plan selected.val old first))
    (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerCurrentPlainValues cones frees plan selected regimes old first) key =
      layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerCurrentPlainValues cones frees plan selected regimes old second) key := by
  let labels := layerPlainValuePopulationLabels frees frees
    (layerSelectionSuccessor plan selected) (layerSelectionSuccessor plan selected)
    (layerCurrentPlainValues cones frees plan selected regimes old first)
    (layerCurrentPlainValues cones frees plan selected regimes old second)
    (fun _ => rfl) (fun _ => rfl) Iff.rfl rfl rfl (by
      rw [layer_plain_matrix_return_indegree_actual, layer_plain_matrix_return_indegree_actual, returnIncrement]) (by
      intro tag
      rw [layer_plain_matrix_population_actual, layer_plain_matrix_population_actual]
      exact populations tag)
  exact layer_plain_future_table_transport cones frees frees labels.val layers _ _ labels.property.1
    _ _ labels.property.2 key

end ReducibleFlow.Formal

