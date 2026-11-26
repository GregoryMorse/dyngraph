module
public import ComputablePopulationMatrices
public import LayerPlainRawMatrixPopulations

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

abbrev LayerPlainCompositionRows (populations : LayerPlainSourceTag → Nat) :=
  NumericPopulationMatrixRows populations layerOutgoingCellClasses

/-- Explicit correct-total fallback; its data do not use a chosen witness. -/
def layerPlainCompositionFallback (populations : LayerPlainSourceTag → Nat) :
    LayerPlainCompositionRows populations := fun tag =>
  numericCompositionPopulation (populations tag) layerOutgoingCellClasses
    ⟨[populations tag, 0, 0, 0],
      (numeric_weak_compositions_mem 4 (populations tag) _).mpr ⟨rfl, by simp⟩⟩

def layerPlainCompositionRowsListing (populations : LayerPlainSourceTag → Nat) :
    FiniteListing (LayerPlainCompositionRows populations) :=
  numericPopulationMatrixRowsListing layerPlainSourceTagListing populations layerOutgoingCellClasses
    (layerPlainCompositionFallback populations)

def layerNumericPlainCompositionCoefficient (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (rows : LayerPlainCompositionRows populations) : Nat :=
  (layerPlainSourceTagListing.elements.map (fun tag =>
    numericSequentialMultinomial (populations tag)
      (numericPopulationParts (populations tag) layerOutgoingCellClasses (rows tag)).val *
      (layerOutgoingCellClasses.elements.map (fun cell =>
        layerNumericPlainClassCellCoefficient summary tag cell ^ ((rows tag).val cell).val)).prod)).prod

theorem layer_numeric_plain_composition_coefficient_exact (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (rows : LayerPlainCompositionRows populations) :
    layerNumericPlainCompositionCoefficient summary populations rows =
      layerNumericPlainRawMatrixWeight summary populations (fun tag cell => ((rows tag).val cell).val) := by
  unfold layerNumericPlainCompositionCoefficient layerNumericPlainRawMatrixWeight
    layerNumericPlainClassRowCoefficient
  apply congrArg List.prod
  apply List.map_congr_left
  intro tag _
  have row := numeric_composition_population_weight (populations tag) layerOutgoingCellClasses
    (numericPopulationParts (populations tag) layerOutgoingCellClasses (rows tag))
  rw [numeric_population_parts_inverse] at row
  rw [row]

theorem layer_numeric_plain_raw_weight_supported_rows (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0) :
    ∀ tag, (layerOutgoingCellClasses.elements.map (counts tag)).sum = populations tag := by
  intro tag
  apply Classical.byContradiction
  intro wrong
  apply supported
  unfold layerNumericPlainRawMatrixWeight
  apply list_product_zero_member
  exact List.mem_map.mpr ⟨tag, layerPlainSourceTagListing.complete tag,
    layer_numeric_plain_row_wrong_total summary tag (populations tag) (counts tag) wrong⟩

/-- Numerical production-style source compiler. The supplied continuation may
depend on all rows simultaneously, and no labeled representative is enumerated. -/
def layerNumericPlainCompositionSum (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat)
    (value : (LayerPlainSourceTag → Bool × Bool → Nat) → Int) : Int :=
  ((layerPlainCompositionRowsListing populations).elements.map (fun rows =>
    (layerNumericPlainCompositionCoefficient summary populations rows : Int) *
      value (fun tag cell => ((rows tag).val cell).val))).sum

theorem layer_numeric_plain_composition_sum_exact (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat)
    (allMatrices : FiniteListing (NumericPopulationMatrix populations (Bool × Bool)))
    (value : NumericPopulationMatrix populations (Bool × Bool) → Int) :
    (allMatrices.elements.map (fun matrix =>
      (layerNumericPlainRawMatrixWeight summary populations (fun tag cell => (matrix tag cell).val) : Int) *
        value matrix)).sum =
      ((layerPlainCompositionRowsListing populations).elements.map (fun rows =>
        (layerNumericPlainCompositionCoefficient summary populations rows : Int) *
          value (numericPopulationRowsMatrix populations layerOutgoingCellClasses rows))).sum := by
  have restricted := numeric_population_matrix_supported_sum layerPlainSourceTagListing populations
    layerOutgoingCellClasses (layerPlainCompositionFallback populations) allMatrices
    (fun matrix => (layerNumericPlainRawMatrixWeight summary populations
      (fun tag cell => (matrix tag cell).val) : Int) * value matrix) (by
      intro matrix wrong
      have zero : layerNumericPlainRawMatrixWeight summary populations
          (fun tag cell => (matrix tag cell).val) = 0 := by
        apply Classical.byContradiction
        intro nonzero
        exact wrong (layer_numeric_plain_raw_weight_supported_rows summary populations _ nonzero)
      rw [zero, Int.natCast_zero, Int.zero_mul])
  refine restricted.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  rw [layer_numeric_plain_composition_coefficient_exact]
  rfl

/-- The actual fixed-alphabet matrix sum is exactly the composition-only
compiler, retaining the original arbitrary continuation. -/
theorem layer_plain_raw_composition_weighted_sum (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (value : LayerPlainRawMatrix frees plan selected old → Int) :
    ((layerPlainRawMatrixListing frees plan selected old).elements.map (fun matrix =>
      (layerPlainRawMatrixWeight frees plan selected old summary matrix : Int) * value matrix)).sum =
      ((layerPlainCompositionRowsListing (layerPlainRawPopulation frees plan selected old)).elements.map
        (fun rows => (layerNumericPlainCompositionCoefficient summary
          (layerPlainRawPopulation frees plan selected old) rows : Int) *
          value (numericPopulationRowsMatrix (layerPlainRawPopulation frees plan selected old)
            layerOutgoingCellClasses rows))).sum :=
  layer_numeric_plain_composition_sum_exact summary (layerPlainRawPopulation frees plan selected old)
    (layerPlainRawMatrixListing frees plan selected old) value

/-- Full numerical row enumeration for the future source transition, not
a scalar or marginal approximation of that transition. -/
theorem layer_plain_summary_composition_future_sum [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool) :
    layerPlainSummaryCellFutureSum cones frees layers plan selected summary old key =
      ((layerPlainCompositionRowsListing (layerPlainRawPopulation frees plan selected.val old)).elements.map
        (fun rows => (layerNumericPlainCompositionCoefficient summary
          (layerPlainRawPopulation frees plan selected.val old) rows : Int) *
          layerPlainRawCanonicalFuture cones frees layers plan selected old summary key
            (numericPopulationRowsMatrix (layerPlainRawPopulation frees plan selected.val old)
              layerOutgoingCellClasses rows))).sum := by
  rw [layer_plain_raw_canonical_sum]
  exact layer_plain_raw_composition_weighted_sum frees plan selected.val old summary
    (layerPlainRawCanonicalFuture cones frees layers plan selected old summary key)

end ReducibleFlow.Formal


