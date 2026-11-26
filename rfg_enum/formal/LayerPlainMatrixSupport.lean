module
public import LayerPlainMatrixPopulations

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- The matrix coefficient is the exact weighted size of its source
cell fiber, not merely a formal product of candidate factors. -/
theorem layer_plain_matrix_cell_fiber_weight (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (matrix : LayerPlainClassMatrix frees plan selected old) :
    ((generalPiListing frees (fun _ => layerOutgoingCellClasses)).elements.map
      (fun cells => (frees.elements.map (fun f =>
        (layerCurrentPlainCellCoefficient cones frees plan selected regimes old f (cells f) : Int))).prod *
          (if layerPlainClassMatrix frees plan selected old cells = matrix then 1 else 0))).sum =
      (layerPlainClassMatrixCoefficient cones frees plan selected regimes old matrix : Int) := by
  have grouped := layer_plain_class_matrix_weighted_sum cones frees plan selected regimes old
    (fun candidate => if candidate = matrix then 1 else 0)
  refine grouped.trans ?_
  let matrices := layerPlainClassMatrixListing frees plan selected old
  have terms : (fun candidate =>
      (layerPlainClassMatrixCoefficient cones frees plan selected regimes old candidate : Int) *
        (if candidate = matrix then 1 else 0)) =
      (fun candidate => if candidate = matrix then
        (layerPlainClassMatrixCoefficient cones frees plan selected regimes old matrix : Int) else 0) := by
    funext candidate
    by_cases same : candidate = matrix
    · subst candidate
      simp only [if_true, Int.mul_one]
    · simp only [if_neg same, Int.mul_zero]
  rw [terms]
  exact sum_map_single_integer matrices.nodup matrix (matrices.complete matrix) _

theorem layer_supported_plain_matrix_realization (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (matrix : LayerPlainClassMatrix frees plan selected old)
    (supported : layerPlainClassMatrixCoefficient cones frees plan selected regimes old matrix ≠ 0) :
    ∃ cells : F → Bool × Bool,
      layerPlainClassMatrix frees plan selected old cells = matrix ∧
        (frees.elements.map (fun f =>
          layerCurrentPlainCellCoefficient cones frees plan selected regimes old f (cells f))).prod ≠ 0 := by
  apply Classical.byContradiction
  intro missing
  have zeroTerms : ∀ cells : F → Bool × Bool,
      (frees.elements.map (fun f =>
        (layerCurrentPlainCellCoefficient cones frees plan selected regimes old f (cells f) : Int))).prod *
        (if layerPlainClassMatrix frees plan selected old cells = matrix then 1 else 0) = 0 := by
    intro cells
    by_cases same : layerPlainClassMatrix frees plan selected old cells = matrix
    · have zero : (frees.elements.map (fun f =>
          layerCurrentPlainCellCoefficient cones frees plan selected regimes old f (cells f))).prod = 0 := by
        apply Classical.byContradiction
        intro nonzero
        exact missing ⟨cells, same, nonzero⟩
      rw [product_map_nat_cast, zero]
      exact Int.zero_mul _
    · rw [if_neg same, Int.mul_zero]
  have zeroSum := congrArg List.sum (List.map_congr_left
    (l := (generalPiListing frees (fun _ => layerOutgoingCellClasses)).elements)
    (fun cells _ => zeroTerms cells))
  have zeroCoefficient : (layerPlainClassMatrixCoefficient cones frees plan selected regimes old matrix : Int) = 0 :=
    (layer_plain_matrix_cell_fiber_weight cones frees plan selected old regimes matrix).symm.trans
      (zeroSum.trans (sum_map_zero_integer _))
  exact supported (Int.ofNat.inj zeroCoefficient)

/-- On positive matrix support, the future is a function only of the
computed merged populations and computed return-indegree increment. -/
theorem layer_supported_plain_matrix_population_future (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime) (old : LayerTrackedValues F)
    (first second : LayerPlainClassMatrix frees plan selected.val old)
    (firstSupported : layerPlainClassMatrixCoefficient cones frees plan selected.val regimes old first ≠ 0)
    (secondSupported : layerPlainClassMatrixCoefficient cones frees plan selected.val regimes old second ≠ 0)
    (populations : ∀ tag, layerPlainMatrixPopulation frees plan selected.val old first tag =
      layerPlainMatrixPopulation frees plan selected.val old second tag)
    (returnIncrement : layerPlainMatrixReturnIncrement frees plan selected.val old second =
      layerPlainMatrixReturnIncrement frees plan selected.val old first)
    (key : Nat × Nat × Bool) :
    layerPlainClassMatrixFuture cones frees layers plan selected regimes old key first =
      layerPlainClassMatrixFuture cones frees layers plan selected regimes old key second := by
  obtain ⟨firstCells, firstMatrix, _⟩ :=
    layer_supported_plain_matrix_realization cones frees plan selected.val old regimes first firstSupported
  obtain ⟨secondCells, secondMatrix, _⟩ :=
    layer_supported_plain_matrix_realization cones frees plan selected.val old regimes second secondSupported
  have futures := layer_plain_matrix_population_future_tables cones frees layers plan selected regimes old
    firstCells secondCells (by intro tag; rw [firstMatrix, secondMatrix]; exact populations tag)
    (by rw [firstMatrix, secondMatrix]; exact returnIncrement) key
  have firstFuture := layer_plain_class_matrix_realization cones frees layers plan selected regimes old key firstCells
  have secondFuture := layer_plain_class_matrix_realization cones frees layers plan selected regimes old key secondCells
  rw [firstMatrix] at firstFuture
  rw [secondMatrix] at secondFuture
  exact firstFuture.trans (futures.trans secondFuture.symm)

end ReducibleFlow.Formal

