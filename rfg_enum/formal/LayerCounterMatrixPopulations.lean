module
public import FiberPopulationPushforward
public import LayerCounterMatrixRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {C : Type u} {F : Type w} {I : Type z}

open Classical

/-- The new cohort merges old previous/older sources, promotes selected
fresh sources, and preserves the return marker and literal counters. -/
noncomputable def layerCounterSuccessorClass (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (classIndex : LayerCurrentCounterClass plan selected old)
    (cell : LayerCurrentCounterCell cones frees plan selected old regimes classIndex) :
    (LayerPlacementCohort × Bool) × (Nat × Nat) :=
  ((if classIndex.val.snd.snd then .previous
      else if classIndex.val.fst.fst = .unplaced then .unplaced else .older,
    classIndex.val.fst.snd),
    (classIndex.val.snd.fst.fst + cell.fst.val,
      classIndex.val.snd.fst.snd + bitValue cell.snd))

theorem layer_counter_successor_class_actual (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f) (f : F) :
    layerCounterSuccessorClass cones frees plan selected.val old regimes
      (layerCurrentCounterTag plan selected.val old f)
      (layerCurrentCounterChoices cones frees plan selected.val old regimes cells f) =
      layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
        (fun g => ((layerCurrentDegreeValues cones frees plan selected regimes old cells).degree g,
          (layerCurrentDegreeValues cones frees plan selected regimes old cells).returnShots g)) f := by
  apply Prod.ext
  · apply Prod.ext
    · change (if decide (selected.val (.inr f)) then .previous
        else if layerPlacementCohort plan (.inr f) = .unplaced then .unplaced else .older) =
          layerPlacementCohort (layerPrefixNextPlan plan selected.val selected.property.1 selected.property.2.1) (.inr f)
      rw [layer_placement_cohort_next]
      by_cases chosen : selected.val (.inr f) <;> simp [chosen]
    · rfl
  · rfl

noncomputable def layerCounterMatrixPopulation (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (project : Nat × Nat → I)
    (matrix : LayerCounterDegreeMatrix cones frees plan selected old regimes)
    (tag : (LayerPlacementCohort × Bool) × I) : Nat :=
  fiberPopulationObservationCount frees (layerCurrentCounterClassListing frees plan selected old)
    (layerCurrentCounterTag plan selected old) (LayerCurrentCounterCell cones frees plan selected old regimes)
    (layerCurrentCounterCellListing cones frees plan selected old regimes) matrix
    (fun classIndex cell =>
      let next := layerCounterSuccessorClass cones frees plan selected old regimes classIndex cell
      (next.fst, project next.snd)) tag

/-- Exact computed successor populations, for any projection of the
raw counters. In particular this covers merged/coarse plain classes and
refined degree/return-bit classes without selecting a representative. -/
theorem layer_counter_matrix_population_actual (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime) (project : Nat × Nat → I)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (tag : (LayerPlacementCohort × Bool) × I) :
    (tagFiberListing frees (layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
      (fun f => project ((layerCurrentDegreeValues cones frees plan selected regimes old cells).degree f,
        (layerCurrentDegreeValues cones frees plan selected regimes old cells).returnShots f))) tag).elements.length =
      layerCounterMatrixPopulation cones frees plan selected.val old regimes project
        (layerCounterDegreeMatrix cones frees plan selected.val old regimes cells) tag := by
  let choices := layerCurrentCounterChoices cones frees plan selected.val old regimes cells
  let observation := fun (classIndex : LayerCurrentCounterClass plan selected.val old)
      (cell : LayerCurrentCounterCell cones frees plan selected.val old regimes classIndex) =>
    let next := layerCounterSuccessorClass cones frees plan selected.val old regimes classIndex cell
    (next.fst, project next.snd)
  have count := fiber_population_observation_count frees
    (layerCurrentCounterClassListing frees plan selected.val old) (layerCurrentCounterTag plan selected.val old)
    (LayerCurrentCounterCell cones frees plan selected.val old regimes)
    (layerCurrentCounterCellListing cones frees plan selected.val old regimes) choices observation tag
  have observations : (fun f => observation (layerCurrentCounterTag plan selected.val old f) (choices f)) =
      layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
        (fun f => project ((layerCurrentDegreeValues cones frees plan selected regimes old cells).degree f,
          (layerCurrentDegreeValues cones frees plan selected regimes old cells).returnShots f)) := by
    funext f
    exact congrArg (fun next => (next.fst, project next.snd))
      (layer_counter_successor_class_actual cones frees plan selected old regimes cells f)
  rw [observations] at count
  exact count

theorem layer_counter_matrix_plain_population_actual (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (tag : (LayerPlacementCohort × Bool) × Bool) :
    (tagFiberListing frees (layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
      (fun f => layerDegreePositiveBit ((layerCurrentDegreeValues cones frees plan selected regimes old cells).degree f)))
      tag).elements.length =
      layerCounterMatrixPopulation cones frees plan selected.val old regimes
        (fun value => layerDegreePositiveBit value.fst)
        (layerCounterDegreeMatrix cones frees plan selected.val old regimes cells) tag :=
  layer_counter_matrix_population_actual cones frees plan selected old regimes
    (fun value => layerDegreePositiveBit value.fst) cells tag

theorem layer_counter_matrix_refined_population_actual (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (tag : (LayerPlacementCohort × Bool) × (Nat × Bool)) :
    (tagFiberListing frees (layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
      (layerRefinedTrackedClass (layerCurrentDegreeValues cones frees plan selected regimes old cells))) tag).elements.length =
      layerCounterMatrixPopulation cones frees plan selected.val old regimes
        (fun value => (value.fst, layerDegreePositiveBit value.snd))
        (layerCounterDegreeMatrix cones frees plan selected.val old regimes cells) tag :=
  layer_counter_matrix_population_actual cones frees plan selected old regimes
    (fun value => (value.fst, layerDegreePositiveBit value.snd)) cells tag

end ReducibleFlow.Formal

