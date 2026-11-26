module
public import LayerNumericSourceCells
public import NumericMultinomialWeights

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

def layerPlacementCohortListing : FiniteListing LayerPlacementCohort where
  elements := [.unplaced, .previous, .older]
  nodup := by simp
  complete := by intro cohort; cases cohort <;> simp

/-- Fixed source alphabet: cohort, virtual return, old positivity, selected. -/
def layerPlainSourceTagListing : FiniteListing LayerPlainSourceTag :=
  productListing (productListing layerPlacementCohortListing boolListing)
    (productListing boolListing boolListing)

theorem layer_plain_source_tag_count : layerPlainSourceTagListing.elements.length = 24 := rfl

abbrev LayerPlainRawMatrix (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) :=
  FiberColorPopulationMatrix frees (layerCurrentPlainClass plan selected old) (fun _ => Bool × Bool)

noncomputable def layerPlainRawMatrix (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (cells : F → Bool × Bool) :
    LayerPlainRawMatrix frees plan selected old :=
  fiberColorPopulationMatrix frees (layerCurrentPlainClass plan selected old) (fun _ => Bool × Bool) cells

noncomputable def layerPlainRawMatrixListing (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) :
    FiniteListing (LayerPlainRawMatrix frees plan selected old) :=
  fiberColorPopulationMatrixListing frees layerPlainSourceTagListing
    (layerCurrentPlainClass plan selected old) (fun _ => Bool × Bool) (fun _ => layerOutgoingCellClasses)

noncomputable def layerPlainRawPopulation (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (tag : LayerPlainSourceTag) : Nat :=
  (tagFiberListing frees (layerCurrentPlainClass plan selected old) tag).elements.length

/-- Completely numerical source-matrix weight over all 24 classes. -/
def layerNumericPlainRawMatrixWeight (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat) : Nat :=
  (layerPlainSourceTagListing.elements.map (fun tag =>
    layerNumericPlainClassRowCoefficient summary tag (populations tag) (counts tag))).prod

noncomputable def layerPlainRawMatrixWeight (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix frees plan selected old) : Nat :=
  layerNumericPlainRawMatrixWeight summary (layerPlainRawPopulation frees plan selected old)
    (fun tag cell => (matrix tag cell).val)

theorem layer_plain_raw_matrix_weight_fiber (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix frees plan selected old) :
    fiberColorPopulationMatrixCoefficient frees layerPlainSourceTagListing
      (layerCurrentPlainClass plan selected old) (fun _ => Bool × Bool)
      (fun _ => layerOutgoingCellClasses) (layerNumericPlainClassCellCoefficient summary) matrix =
      layerPlainRawMatrixWeight frees plan selected old summary matrix := by
  classical
  unfold fiberColorPopulationMatrixCoefficient layerPlainRawMatrixWeight layerNumericPlainRawMatrixWeight
    layerNumericPlainClassRowCoefficient layerPlainRawPopulation
  apply congrArg List.prod
  apply List.map_congr_left
  intro tag _
  rw [color_population_vector_coefficient_numeric]
  rfl

/-- Every labeled source-cell sum groups over the fixed alphabet, not an
image-class type. Empty fibers are included with their exact unit row. -/
theorem layer_plain_raw_matrix_weighted_sum (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (value : LayerPlainRawMatrix frees plan selected old → Int) :
    ((generalPiListing frees (fun _ => layerOutgoingCellClasses)).elements.map (fun cells =>
      (frees.elements.map (fun f =>
        (layerNumericPlainCellCoefficient (layerPlainSummarySourceData plan summary f).fst
          (layerDegreePositiveBit (old.degree f)) (layerPlainSummarySourceData plan summary f).snd (cells f) : Int))).prod *
        value (layerPlainRawMatrix frees plan selected old cells))).sum =
      ((layerPlainRawMatrixListing frees plan selected old).elements.map (fun matrix =>
        (layerPlainRawMatrixWeight frees plan selected old summary matrix : Int) * value matrix)).sum := by
  have left := congrArg List.sum (List.map_congr_left
    (l := (generalPiListing frees (fun _ => layerOutgoingCellClasses)).elements) (fun cells _ =>
      congrArg (fun weight => weight * value (layerPlainRawMatrix frees plan selected old cells))
        (congrArg List.prod (List.map_congr_left (l := frees.elements) (fun f _ =>
          congrArg (fun n : Nat => (n : Int))
            (layer_numeric_plain_class_cell_actual plan selected old summary f (cells f)).symm)))))
  have grouped := fiber_color_population_matrix_weighted_sum frees layerPlainSourceTagListing
    (layerCurrentPlainClass plan selected old) (fun _ => Bool × Bool) (fun _ => layerOutgoingCellClasses)
    (layerNumericPlainClassCellCoefficient summary) value
  refine left.trans (grouped.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro matrix _
  rw [layer_plain_raw_matrix_weight_fiber]

theorem layer_plain_raw_matrix_supported_rows (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix frees plan selected old)
    (supported : layerPlainRawMatrixWeight frees plan selected old summary matrix ≠ 0)
    (tag : LayerPlainSourceTag) :
    (layerOutgoingCellClasses.elements.map (fun cell => (matrix tag cell).val)).sum =
      layerPlainRawPopulation frees plan selected old tag := by
  classical
  apply Classical.byContradiction
  intro wrong
  apply supported
  unfold layerPlainRawMatrixWeight layerNumericPlainRawMatrixWeight
  apply list_product_zero_member
  exact List.mem_map.mpr ⟨tag, layerPlainSourceTagListing.complete tag,
    layer_numeric_plain_row_wrong_total summary tag (layerPlainRawPopulation frees plan selected old tag)
      (fun cell => (matrix tag cell).val) wrong⟩

theorem layer_plain_raw_matrix_row_sequential_weight (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (matrix : LayerPlainRawMatrix frees plan selected old) (tag : LayerPlainSourceTag) :
    numericPopulationSequentialCoefficient (layerPlainRawPopulation frees plan selected old tag)
      layerOutgoingCellClasses.elements (fun cell => (matrix tag cell).val) =
    numericColorPopulationCoefficient (layerPlainRawPopulation frees plan selected old tag)
      layerOutgoingCellClasses.elements (fun cell => (matrix tag cell).val) :=
  numeric_population_sequential_coefficient_exact _ _ _

end ReducibleFlow.Formal

