module
public import LayerSupportedDegreeCells

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- The matrix coefficient is the exact weighted size of its source
cell fiber, not merely a formal product of candidate factors. -/
theorem layer_counter_matrix_cell_fiber_weight (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (matrix : LayerCounterDegreeMatrix cones frees plan selected old regimes) :
    ((generalPiListing frees (layerCurrentDegreeCellListing cones frees plan selected regimes)).elements.map
      (fun cells => (frees.elements.map (fun f =>
        (layerCurrentDegreeCellCoefficient cones frees plan selected regimes f (cells f) : Int))).prod *
          (if layerCounterDegreeMatrix cones frees plan selected old regimes cells = matrix then 1 else 0))).sum =
      (layerCounterDegreeMatrixCoefficient cones frees plan selected old regimes matrix : Int) := by
  have grouped := layer_counter_degree_matrix_weighted_sum cones frees plan selected old regimes
    (fun candidate => if candidate = matrix then 1 else 0)
  refine grouped.trans ?_
  let matrices := layerCounterDegreeMatrixListing cones frees plan selected old regimes
  have terms : (fun candidate =>
      (layerCounterDegreeMatrixCoefficient cones frees plan selected old regimes candidate : Int) *
        (if candidate = matrix then 1 else 0)) =
      (fun candidate => if candidate = matrix then
        (layerCounterDegreeMatrixCoefficient cones frees plan selected old regimes matrix : Int) else 0) := by
    funext candidate
    by_cases same : candidate = matrix
    · subst candidate
      simp only [if_true, Int.mul_one]
    · simp only [if_neg same, Int.mul_zero]
  rw [terms]
  exact sum_map_single_integer matrices.nodup matrix (matrices.complete matrix) _

theorem layer_supported_counter_matrix_realization (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (matrix : LayerCounterDegreeMatrix cones frees plan selected old regimes)
    (supported : layerCounterDegreeMatrixCoefficient cones frees plan selected old regimes matrix ≠ 0) :
    ∃ cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected regimes f,
      layerCounterDegreeMatrix cones frees plan selected old regimes cells = matrix ∧
        (frees.elements.map (fun f =>
          layerCurrentDegreeCellCoefficient cones frees plan selected regimes f (cells f))).prod ≠ 0 := by
  apply Classical.byContradiction
  intro missing
  have zeroTerms : ∀ cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected regimes f,
      (frees.elements.map (fun f =>
        (layerCurrentDegreeCellCoefficient cones frees plan selected regimes f (cells f) : Int))).prod *
        (if layerCounterDegreeMatrix cones frees plan selected old regimes cells = matrix then 1 else 0) = 0 := by
    intro cells
    by_cases same : layerCounterDegreeMatrix cones frees plan selected old regimes cells = matrix
    · have zero : (frees.elements.map (fun f =>
          layerCurrentDegreeCellCoefficient cones frees plan selected regimes f (cells f))).prod = 0 := by
        apply Classical.byContradiction
        intro nonzero
        exact missing ⟨cells, same, nonzero⟩
      rw [product_map_nat_cast, zero]
      exact Int.zero_mul _
    · rw [if_neg same, Int.mul_zero]
  have zeroSum := congrArg List.sum (List.map_congr_left
    (l := (generalPiListing frees (layerCurrentDegreeCellListing cones frees plan selected regimes)).elements)
    (fun cells _ => zeroTerms cells))
  have zeroCoefficient : (layerCounterDegreeMatrixCoefficient cones frees plan selected old regimes matrix : Int) = 0 :=
    (layer_counter_matrix_cell_fiber_weight cones frees plan selected old regimes matrix).symm.trans
      (zeroSum.trans (sum_map_zero_integer _))
  exact supported (Int.ofNat.inj zeroCoefficient)

theorem layer_supported_refined_population_future_tables (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (old : LayerTrackedValues F) (valid : LayerReturnCounterInvariant plan old)
    (first second : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (firstSupported : (frees.elements.map (fun f =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (first f))).prod ≠ 0)
    (secondSupported : (frees.elements.map (fun f =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (second f))).prod ≠ 0)
    (same : ∀ tag, layerCounterMatrixPopulation cones frees plan selected.val old regimes
        (fun value => (value.fst, layerDegreePositiveBit value.snd))
        (layerCounterDegreeMatrix cones frees plan selected.val old regimes first) tag =
      layerCounterMatrixPopulation cones frees plan selected.val old regimes
        (fun value => (value.fst, layerDegreePositiveBit value.snd))
        (layerCounterDegreeMatrix cones frees plan selected.val old regimes second) tag)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old first) key =
      layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerCurrentDegreeValues cones frees plan selected regimes old second) key ∧
    layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old first) key histogram =
      layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerCurrentDegreeValues cones frees plan selected regimes old second) key histogram := by
  have firstValid := layer_supported_degree_values_return_invariant cones frees plan selected regimes enabled old valid
    first firstSupported
  have secondValid := layer_supported_degree_values_return_invariant cones frees plan selected regimes enabled old valid
    second secondSupported
  let labels := layerRefinedValuePopulationLabels frees frees
    (layerSelectionSuccessor plan selected) (layerSelectionSuccessor plan selected)
    (layerCurrentDegreeValues cones frees plan selected regimes old first)
    (layerCurrentDegreeValues cones frees plan selected regimes old second)
    (fun f => (firstValid.shots f).1) (fun f => (secondValid.shots f).1)
    firstValid.direct.1 secondValid.direct.1 (fun _ => rfl) (fun _ => rfl) Iff.rfl rfl rfl (by
      intro tag
      rw [layer_counter_matrix_refined_population_actual, layer_counter_matrix_refined_population_actual]
      exact same tag)
  exact ⟨layer_future_plain_table_transport cones frees frees labels.val layers _ _ labels.property.1
      _ _ labels.property.2 key,
    layer_future_refined_table_transport cones frees frees labels.val layers _ _ labels.property.1
      _ _ labels.property.2 key histogram⟩

/-- On nonzero matrix support the actual future values descend further
to the computed merged refined populations. The matrix itself and its
literal source representatives carry no additional future information. -/
theorem layer_supported_counter_matrix_population_future (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (old : LayerTrackedValues F) (valid : LayerReturnCounterInvariant plan old)
    (first second : LayerCounterDegreeMatrix cones frees plan selected.val old regimes)
    (firstSupported : layerCounterDegreeMatrixCoefficient cones frees plan selected.val old regimes first ≠ 0)
    (secondSupported : layerCounterDegreeMatrixCoefficient cones frees plan selected.val old regimes second ≠ 0)
    (same : ∀ tag, layerCounterMatrixPopulation cones frees plan selected.val old regimes
        (fun value => (value.fst, layerDegreePositiveBit value.snd)) first tag =
      layerCounterMatrixPopulation cones frees plan selected.val old regimes
        (fun value => (value.fst, layerDegreePositiveBit value.snd)) second tag)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerCounterMatrixPlainFuture cones frees layers plan selected old regimes key first =
      layerCounterMatrixPlainFuture cones frees layers plan selected old regimes key second ∧
    layerCounterMatrixRefinedFuture cones frees layers plan selected old regimes key histogram first =
      layerCounterMatrixRefinedFuture cones frees layers plan selected old regimes key histogram second := by
  obtain ⟨firstCells, firstMatrix, firstCellsSupported⟩ :=
    layer_supported_counter_matrix_realization cones frees plan selected.val old regimes first firstSupported
  obtain ⟨secondCells, secondMatrix, secondCellsSupported⟩ :=
    layer_supported_counter_matrix_realization cones frees plan selected.val old regimes second secondSupported
  have futures := layer_supported_refined_population_future_tables cones frees layers plan selected regimes enabled
    old valid firstCells secondCells firstCellsSupported secondCellsSupported (by
      intro tag
      rw [firstMatrix, secondMatrix]
      exact same tag) key histogram
  have firstPlain := layer_counter_matrix_plain_realization cones frees layers plan selected old regimes key firstCells
  have secondPlain := layer_counter_matrix_plain_realization cones frees layers plan selected old regimes key secondCells
  have firstRefined := layer_counter_matrix_refined_realization cones frees layers plan selected old regimes key histogram firstCells
  have secondRefined := layer_counter_matrix_refined_realization cones frees layers plan selected old regimes key histogram secondCells
  rw [firstMatrix] at firstPlain firstRefined
  rw [secondMatrix] at secondPlain secondRefined
  exact ⟨firstPlain.trans (futures.1.trans secondPlain.symm),
    firstRefined.trans (futures.2.trans secondRefined.symm)⟩

end ReducibleFlow.Formal

