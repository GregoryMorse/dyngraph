module
public import LayerCounterMatrixSupport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {C : Type u} {F : Type w} {I : Type z}

open Classical

theorem layer_supported_idle_class_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (supported : (frees.elements.map (fun f =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (cells f))).prod ≠ 0)
    (f : F)
    (idle : layerPlacementCohort (layerSelectionSuccessor plan selected) (.inr f) = .previous ∨
      layerPlacementCohort (layerSelectionSuccessor plan selected) (.inr f) = .unplaced ∨
        (layerSelectionSuccessor plan selected).ret = some f) :
    (layerCurrentDegreeValues cones frees plan selected regimes old cells).degree f = 0 ∧
      (layerCurrentDegreeValues cones frees plan selected regimes old cells).returnShots f = 0 := by
  rcases idle with previous | unplaced | isReturn
  · exact layer_supported_previous_cohort_zero cones frees plan selected regimes old valid cells supported f previous
  · exact layer_supported_degree_values_idle_invariant cones frees plan selected regimes old valid cells supported f
      (Or.inl ((layer_placement_cohort_unplaced (layerSelectionSuccessor plan selected) (.inr f)).mp unplaced))
  · exact layer_supported_degree_values_idle_invariant cones frees plan selected regimes old valid cells supported f
      (Or.inr isReturn)

/-- Every nonzero matrix has precisely the forced zero-counter support
for the fresh previous cohort, the unplaced sources, and the return.
The result covers both plain and refined projections of those counters. -/
theorem layer_counter_matrix_idle_population_support (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (project : Nat × Nat → I) (matrix : LayerCounterDegreeMatrix cones frees plan selected.val old regimes)
    (supported : layerCounterDegreeMatrixCoefficient cones frees plan selected.val old regimes matrix ≠ 0)
    (tag : (LayerPlacementCohort × Bool) × I)
    (idle : tag.fst.fst = .previous ∨ tag.fst.fst = .unplaced ∨ tag.fst.snd = true)
    (different : tag.snd ≠ project (0, 0)) :
    layerCounterMatrixPopulation cones frees plan selected.val old regimes project matrix tag = 0 := by
  obtain ⟨cells, named, nonzero⟩ :=
    layer_supported_counter_matrix_realization cones frees plan selected.val old regimes matrix supported
  have count := layer_counter_matrix_population_actual cones frees plan selected old regimes project cells tag
  rw [named] at count
  rw [← count]
  change (subtypeListing frees (fun f => layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
    (fun g => project ((layerCurrentDegreeValues cones frees plan selected regimes old cells).degree g,
      (layerCurrentDegreeValues cones frees plan selected regimes old cells).returnShots g)) f = tag)).elements.length = 0
  rw [selection_size_listing]
  apply (selection_size_zero_iff_absent frees _).mpr
  intro f hit
  have cohort := congrArg (fun output => output.fst.fst) hit
  have returnMarker := congrArg (fun output => output.fst.snd) hit
  have value := congrArg Prod.snd hit
  have actualIdle : layerPlacementCohort (layerSelectionSuccessor plan selected) (.inr f) = .previous ∨
      layerPlacementCohort (layerSelectionSuccessor plan selected) (.inr f) = .unplaced ∨
        (layerSelectionSuccessor plan selected).ret = some f := by
    rcases idle with previous | unplaced | isReturn
    · exact Or.inl (cohort.trans previous)
    · exact Or.inr (Or.inl (cohort.trans unplaced))
    · apply Or.inr ∘ Or.inr
      apply of_decide_eq_true
      exact returnMarker.trans isReturn
  have zero := layer_supported_idle_class_zero cones frees plan selected regimes old valid cells nonzero f actualIdle
  have pair : ((layerCurrentDegreeValues cones frees plan selected regimes old cells).degree f,
      (layerCurrentDegreeValues cones frees plan selected regimes old cells).returnShots f) = (0, 0) :=
    Prod.ext zero.1 zero.2
  exact different (value.symm.trans (congrArg project pair))

end ReducibleFlow.Formal

