module
public import LayerCounterMatrixPopulations

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- The merged plain populations, not the full joint matrix or exact
past degree magnitudes, determine the complete relative-key future. -/
theorem layer_counter_population_plain_future (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (first second : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (same : ∀ tag, layerCounterMatrixPopulation cones frees plan selected.val old regimes
        (fun value => layerDegreePositiveBit value.fst)
        (layerCounterDegreeMatrix cones frees plan selected.val old regimes first) tag =
      layerCounterMatrixPopulation cones frees plan selected.val old regimes
        (fun value => layerDegreePositiveBit value.fst)
        (layerCounterDegreeMatrix cones frees plan selected.val old regimes second) tag)
    (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones frees (layerSelectionSuccessor plan selected)
      (layerRelativePlainValue (layerCurrentDegreeValues cones frees plan selected regimes old first)) key =
      layerFuturePlainEvaluation cones frees (layerSelectionSuccessor plan selected)
        (layerRelativePlainValue (layerCurrentDegreeValues cones frees plan selected regimes old second)) key := by
  apply layer_plain_relative_population_complete_future cones frees frees
    (layerSelectionSuccessor plan selected) (layerSelectionSuccessor plan selected)
    (layerCurrentDegreeValues cones frees plan selected regimes old first)
    (layerCurrentDegreeValues cones frees plan selected regimes old second)
    (fun _ => rfl) (fun _ => rfl) Iff.rfl ?_ key
  intro tag
  rw [layer_counter_matrix_plain_population_actual, layer_counter_matrix_plain_population_actual]
  exact same tag

/-- Refined merged populations determine both complete future tables.
The one-shot bounds are explicit; the support lemma below supplies them
for every nonzero signed source-cell branch. -/
theorem layer_counter_population_refined_future (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (first second : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (firstShot : ∀ f, (layerCurrentDegreeValues cones frees plan selected regimes old first).returnShots f ≤ 1)
    (secondShot : ∀ f, (layerCurrentDegreeValues cones frees plan selected regimes old second).returnShots f ≤ 1)
    (firstReturn : (layerCurrentDegreeValues cones frees plan selected regimes old first).returnDirect ≤ 1)
    (same : ∀ tag, layerCounterMatrixPopulation cones frees plan selected.val old regimes
        (fun value => (value.fst, layerDegreePositiveBit value.snd))
        (layerCounterDegreeMatrix cones frees plan selected.val old regimes first) tag =
      layerCounterMatrixPopulation cones frees plan selected.val old regimes
        (fun value => (value.fst, layerDegreePositiveBit value.snd))
        (layerCounterDegreeMatrix cones frees plan selected.val old regimes second) tag)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFuturePlainEvaluation cones frees (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old first) key =
      layerFuturePlainEvaluation cones frees (layerSelectionSuccessor plan selected)
        (layerCurrentDegreeValues cones frees plan selected regimes old second) key ∧
    layerFutureRefinedPopulationEvaluation cones frees (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old first) key histogram =
      layerFutureRefinedPopulationEvaluation cones frees (layerSelectionSuccessor plan selected)
        (layerCurrentDegreeValues cones frees plan selected regimes old second) key histogram := by
  apply layer_refined_counter_population_complete_future cones frees frees
    (layerSelectionSuccessor plan selected) (layerSelectionSuccessor plan selected)
    (layerCurrentDegreeValues cones frees plan selected regimes old first)
    (layerCurrentDegreeValues cones frees plan selected regimes old second)
    firstShot secondShot firstReturn firstReturn
    (fun _ => rfl) (fun _ => rfl) Iff.rfl rfl rfl ?_ key histogram
  intro tag
  rw [layer_counter_matrix_refined_population_actual, layer_counter_matrix_refined_population_actual]
  exact same tag

end ReducibleFlow.Formal

