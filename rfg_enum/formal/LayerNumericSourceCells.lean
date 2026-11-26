module
public import LayerNumericPacketTransition
public import LayerPlainMatrixSupport
public import FiberPopulationRealizer

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

abbrev LayerPlainSourceTag := (LayerPlacementCohort × Bool) × (Bool × Bool)

/-- Source alphabet data from a cohort and return marker, with no vertex sample. -/
def layerNumericCohortSourceData (summary : LayerPlainRegimeSummary)
    (tag : LayerPlacementCohort × Bool) : Nat × Bool :=
  if tag.snd then (0, false) else
    match tag.fst with
    | .unplaced => (0, false)
    | .previous => (summary.previousTargets, summary.previousReturn)
    | .older => (summary.olderTargets, summary.olderReturn)

theorem layer_plain_summary_source_data_cohort (plan : LayerPrefixPlan C F)
    (summary : LayerPlainRegimeSummary) (f : F) :
    layerPlainSummarySourceData plan summary f =
      layerNumericCohortSourceData summary (layerFreeCohortTag plan f) := by
  classical
  by_cases named : plan.ret = some f
  · simp [layerPlainSummarySourceData, layerNumericCohortSourceData, layerFreeCohortTag, named]
  · by_cases zero : plan.position (.inr f) = 0
    · simp [layerPlainSummarySourceData, layerNumericCohortSourceData, layerFreeCohortTag,
        layerPlacementCohort, named, zero]
    · have positive : 0 < plan.position (.inr f) := by omega
      by_cases previous : plan.position (.inr f) = plan.depth
      · have depthPositive : 0 < plan.depth := by omega
        have depthNonzero : plan.depth ≠ 0 := by omega
        simp [layerPlainSummarySourceData, layerNumericCohortSourceData, layerFreeCohortTag,
          layerPlacementCohort, named, previous, depthPositive, depthNonzero]
      · simp [layerPlainSummarySourceData, layerNumericCohortSourceData, layerFreeCohortTag,
          layerPlacementCohort, named, zero, positive, previous]

def layerNumericPlainClassCellCoefficient (summary : LayerPlainRegimeSummary)
    (tag : LayerPlainSourceTag) (cell : Bool × Bool) : Nat :=
  layerNumericPlainCellCoefficient (layerNumericCohortSourceData summary tag.fst).fst tag.snd.fst
    (layerNumericCohortSourceData summary tag.fst).snd cell

theorem layer_numeric_plain_class_cell_actual (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (f : F) (cell : Bool × Bool) :
    layerNumericPlainClassCellCoefficient summary (layerCurrentPlainClass plan selected old f) cell =
      layerNumericPlainCellCoefficient (layerPlainSummarySourceData plan summary f).fst
        (layerDegreePositiveBit (old.degree f)) (layerPlainSummarySourceData plan summary f).snd cell := by
  rw [layer_plain_summary_source_data_cohort]
  rfl

theorem layer_plain_class_cell_coefficient_numeric (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (classIndex : LayerCurrentPlainClass plan selected.val old)
    (cell : Bool × Bool) :
    layerPlainClassCellCoefficient cones frees plan selected.val regimes old classIndex cell =
      layerNumericPlainClassCellCoefficient (layerPlainRegimeSummary cones frees plan selected regimes)
        classIndex.val cell := by
  unfold layerPlainClassCellCoefficient
  rw [layer_plain_summary_coefficient_exact]
  rw [← layer_numeric_plain_class_cell_actual plan selected.val old]
  rw [layer_current_plain_class_sample]

/-- Four-cell row coefficient: arithmetic row-sum guard, exact multinomial,
and the product of the technology-cell powers. -/
def layerNumericPlainClassRowCoefficient (summary : LayerPlainRegimeSummary)
    (tag : LayerPlainSourceTag) (population : Nat) (counts : Bool × Bool → Nat) : Nat :=
  numericColorPopulationCoefficient population layerOutgoingCellClasses.elements counts *
    (layerOutgoingCellClasses.elements.map (fun cell =>
      layerNumericPlainClassCellCoefficient summary tag cell ^ counts cell)).prod

noncomputable def layerPlainSummaryMatrixCoefficient (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainClassMatrix frees plan selected old) : Nat :=
  ((layerCurrentPlainClassListing frees plan selected old).elements.map (fun classIndex =>
    layerNumericPlainClassRowCoefficient summary classIndex.val
      (tagFiberListing frees (layerCurrentPlainClassTag plan selected old) classIndex).elements.length
      (fun cell => (matrix classIndex cell).val))).prod

theorem layer_plain_summary_matrix_coefficient_fiber (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainClassMatrix frees plan selected old) :
    fiberColorPopulationMatrixCoefficient frees (layerCurrentPlainClassListing frees plan selected old)
      (layerCurrentPlainClassTag plan selected old) (fun _ => Bool × Bool)
      (fun _ => layerOutgoingCellClasses)
      (fun classIndex => layerNumericPlainClassCellCoefficient summary classIndex.val) matrix =
      layerPlainSummaryMatrixCoefficient frees plan selected old summary matrix := by
  classical
  unfold fiberColorPopulationMatrixCoefficient layerPlainSummaryMatrixCoefficient
    layerNumericPlainClassRowCoefficient
  apply congrArg List.prod
  apply List.map_congr_left
  intro classIndex _
  rw [color_population_vector_coefficient_numeric]
  rfl


theorem layer_plain_class_matrix_coefficient_numeric (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (matrix : LayerPlainClassMatrix frees plan selected.val old) :
    layerPlainClassMatrixCoefficient cones frees plan selected.val regimes old matrix =
      layerPlainSummaryMatrixCoefficient frees plan selected.val old
        (layerPlainRegimeSummary cones frees plan selected regimes) matrix := by
  classical
  unfold layerPlainClassMatrixCoefficient fiberColorPopulationMatrixCoefficient
    layerPlainSummaryMatrixCoefficient layerNumericPlainClassRowCoefficient
  apply congrArg List.prod
  apply List.map_congr_left
  intro classIndex _
  rw [color_population_vector_coefficient_numeric]
  apply congrArg (fun product => numericColorPopulationCoefficient
    (tagFiberListing frees (layerCurrentPlainClassTag plan selected.val old) classIndex).elements.length
    layerOutgoingCellClasses.elements (fun cell => (matrix classIndex cell).val) * product)
  unfold colorPopulationCellProduct
  apply congrArg List.prod
  apply List.map_congr_left
  intro cell _
  rw [layer_plain_class_cell_coefficient_numeric]

theorem layer_numeric_plain_row_wrong_total (summary : LayerPlainRegimeSummary)
    (tag : LayerPlainSourceTag) (population : Nat) (counts : Bool × Bool → Nat)
    (wrong : (layerOutgoingCellClasses.elements.map counts).sum ≠ population) :
    layerNumericPlainClassRowCoefficient summary tag population counts = 0 := by
  unfold layerNumericPlainClassRowCoefficient
  rw [numeric_color_population_wrong_total population layerOutgoingCellClasses.elements counts wrong, Nat.zero_mul]

end ReducibleFlow.Formal

