module
public import LayerCurrentSourceCohorts
public import FiniteImageWeightedGrouping
public import DependentPiLabelTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- Full raw source class, including the selected-fresh marker. Return
counts remain integers here; the one-shot invariant permits their later
replacement by Boolean bits without changing any class. -/
noncomputable def layerCurrentCounterClass (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (value : LayerTrackedValues F) (f : F) :
    (LayerPlacementCohort × Bool) × ((Nat × Nat) × Bool) :=
  (layerFreeCohortTag plan f, ((value.degree f, value.returnShots f), decide (selected (.inr f))))

abbrev LayerCurrentCounterClass (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (value : LayerTrackedValues F) :=
  FiniteTagImage (layerCurrentCounterClass plan selected value)

noncomputable def layerCurrentCounterTag (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (value : LayerTrackedValues F) (f : F) : LayerCurrentCounterClass plan selected value :=
  finiteTagImageTag (layerCurrentCounterClass plan selected value) f

noncomputable def layerCurrentCounterClassListing (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (value : LayerTrackedValues F) :
    FiniteListing (LayerCurrentCounterClass plan selected value) :=
  finiteTagImageListing frees (layerCurrentCounterClass plan selected value)

noncomputable def layerCurrentCounterSample (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (value : LayerTrackedValues F)
    (classIndex : LayerCurrentCounterClass plan selected value) : F :=
  Classical.choose classIndex.property

theorem layer_current_counter_sample (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (value : LayerTrackedValues F) (classIndex : LayerCurrentCounterClass plan selected value) :
    layerCurrentCounterClass plan selected value (layerCurrentCounterSample plan selected value classIndex) =
      classIndex.val := Classical.choose_spec classIndex.property

theorem layer_current_counter_sample_cohort (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (value : LayerTrackedValues F) (f : F) :
    layerFreeCohortTag plan f = layerFreeCohortTag plan
      (layerCurrentCounterSample plan selected value (layerCurrentCounterTag plan selected value f)) := by
  have sample := layer_current_counter_sample plan selected value (layerCurrentCounterTag plan selected value f)
  exact (congrArg Prod.fst sample).symm

abbrev LayerCurrentCounterCell (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (value : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (classIndex : LayerCurrentCounterClass plan selected value) :=
  LayerCurrentDegreeCell cones frees plan selected regimes (layerCurrentCounterSample plan selected value classIndex)

noncomputable def layerCurrentCounterCellListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (value : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (classIndex : LayerCurrentCounterClass plan selected value) :
    FiniteListing (LayerCurrentCounterCell cones frees plan selected value regimes classIndex) :=
  layerCurrentDegreeCellListing cones frees plan selected regimes
    (layerCurrentCounterSample plan selected value classIndex)

noncomputable def layerCurrentCounterCellCoefficient (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (value : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (classIndex : LayerCurrentCounterClass plan selected value)
    (cell : LayerCurrentCounterCell cones frees plan selected value regimes classIndex) : Nat :=
  layerCurrentDegreeCellCoefficient cones frees plan selected regimes
    (layerCurrentCounterSample plan selected value classIndex) cell

noncomputable def layerCurrentCounterCellLabels (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (value : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F) :
    LabelIso (LayerCurrentDegreeCell cones frees plan selected regimes f)
      (LayerCurrentCounterCell cones frees plan selected value regimes (layerCurrentCounterTag plan selected value f)) :=
  layerCurrentCohortDegreeLabels cones frees plan selected regimes f
    (layerCurrentCounterSample plan selected value (layerCurrentCounterTag plan selected value f))
    (layer_current_counter_sample_cohort plan selected value f)

theorem layer_current_counter_cell_coefficient (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (value : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F)
    (cell : LayerCurrentDegreeCell cones frees plan selected regimes f) :
    layerCurrentCounterCellCoefficient cones frees plan selected value regimes (layerCurrentCounterTag plan selected value f)
      ((layerCurrentCounterCellLabels cones frees plan selected value regimes f).forward cell) =
      layerCurrentDegreeCellCoefficient cones frees plan selected regimes f cell :=
  layer_current_degree_cell_cohort_coefficient cones frees plan selected regimes f
    (layerCurrentCounterSample plan selected value (layerCurrentCounterTag plan selected value f))
    (layer_current_counter_sample_cohort plan selected value f) cell

abbrev LayerCounterDegreeMatrix (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (value : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) :=
  FiberColorPopulationMatrix frees (layerCurrentCounterTag plan selected value)
    (LayerCurrentCounterCell cones frees plan selected value regimes)

noncomputable def layerCounterDegreeMatrix (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (value : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected regimes f) :
    LayerCounterDegreeMatrix cones frees plan selected value regimes :=
  fiberColorPopulationMatrix frees (layerCurrentCounterTag plan selected value)
    (LayerCurrentCounterCell cones frees plan selected value regimes)
    (fun f => (layerCurrentCounterCellLabels cones frees plan selected value regimes f).forward (cells f))

noncomputable def layerCounterDegreeMatrixListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (value : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) :
    FiniteListing (LayerCounterDegreeMatrix cones frees plan selected value regimes) :=
  fiberColorPopulationMatrixListing frees (layerCurrentCounterClassListing frees plan selected value)
    (layerCurrentCounterTag plan selected value) (LayerCurrentCounterCell cones frees plan selected value regimes)
    (layerCurrentCounterCellListing cones frees plan selected value regimes)

noncomputable def layerCounterDegreeMatrixCoefficient (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (value : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (matrix : LayerCounterDegreeMatrix cones frees plan selected value regimes) : Nat :=
  fiberColorPopulationMatrixCoefficient frees (layerCurrentCounterClassListing frees plan selected value)
    (layerCurrentCounterTag plan selected value) (LayerCurrentCounterCell cones frees plan selected value regimes)
    (layerCurrentCounterCellListing cones frees plan selected value regimes)
    (layerCurrentCounterCellCoefficient cones frees plan selected value regimes) matrix

/-- The literal heterogeneous degree-cell assignments aggregate into
joint cohort/counter population matrices. Prototype sources only give
typed cell coordinates; their labels preserve every actual coefficient. -/
theorem layer_counter_degree_matrix_weighted_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (value : LayerCounterDegreeMatrix cones frees plan selected old regimes → Int) :
    ((generalPiListing frees (layerCurrentDegreeCellListing cones frees plan selected regimes)).elements.map
      (fun cells => (frees.elements.map (fun f =>
        (layerCurrentDegreeCellCoefficient cones frees plan selected regimes f (cells f) : Int))).prod *
          value (layerCounterDegreeMatrix cones frees plan selected old regimes cells))).sum =
      ((layerCounterDegreeMatrixListing cones frees plan selected old regimes).elements.map (fun matrix =>
        (layerCounterDegreeMatrixCoefficient cones frees plan selected old regimes matrix : Int) * value matrix)).sum := by
  let tags := layerCurrentCounterTag plan selected old
  let cells := LayerCurrentCounterCell cones frees plan selected old regimes
  let cellClasses := layerCurrentCounterCellListing cones frees plan selected old regimes
  let coefficients := layerCurrentCounterCellCoefficient cones frees plan selected old regimes
  let labels := dependentPiFiberwiseLabels
    (LayerCurrentDegreeCell cones frees plan selected regimes) (fun f => cells (tags f))
    (layerCurrentCounterCellLabels cones frees plan selected old regimes)
  let first := fun choices : ∀ f, LayerCurrentDegreeCell cones frees plan selected regimes f =>
    (frees.elements.map (fun f =>
      (layerCurrentDegreeCellCoefficient cones frees plan selected regimes f (choices f) : Int))).prod *
        value (layerCounterDegreeMatrix cones frees plan selected old regimes choices)
  let second := fun choices : ∀ f, cells (tags f) =>
    (frees.elements.map (fun f => (coefficients (tags f) (choices f) : Int))).prod *
      value (fiberColorPopulationMatrix frees tags cells choices)
  have transported := weighted_sum_relabel_integer
    (generalPiListing frees (layerCurrentDegreeCellListing cones frees plan selected regimes))
    (generalPiListing frees (fun f => cellClasses (tags f))) labels first second (by
      intro choices
      apply congrArg (fun weight => weight * value (layerCounterDegreeMatrix cones frees plan selected old regimes choices))
      apply congrArg List.prod
      apply List.map_congr_left
      intro f _
      exact congrArg (fun n : Nat => (n : Int))
        (layer_current_counter_cell_coefficient cones frees plan selected old regimes f (choices f)).symm)
  exact transported.trans (fiber_color_population_matrix_weighted_sum frees
    (layerCurrentCounterClassListing frees plan selected old) tags cells cellClasses coefficients value)

end ReducibleFlow.Formal

