module
public import LayerRegimeMatrixReindexing
public import ContainedSubsets

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w} {V : Type q}

open Classical

abbrev LayerRegimeSourceRows (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) :=
  ∀ f, {v : V // LayerRegimeFreeAllowed profiles regimes f v} → Prop

noncomputable def layerRegimeSourceRowsListing (frees : FiniteListing F) (vertices : FiniteListing V)
    (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime) :
    FiniteListing (LayerRegimeSourceRows profiles regimes) :=
  generalPiListing frees (fun f =>
    let targets := subtypeListing vertices (LayerRegimeFreeAllowed profiles regimes f)
    predicateListing targets.elements targets.complete)

def regimeMatrixToSourceRows (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) (matrix : LayerRegimeFreeMatrix profiles regimes) :
    LayerRegimeSourceRows profiles regimes :=
  fun f => subsetRestriction (LayerRegimeFreeAllowed profiles regimes f) (matrix.val f)

def regimeSourceRowsToMatrix (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) (rows : LayerRegimeSourceRows profiles regimes) :
    LayerRegimeFreeMatrix profiles regimes :=
  ⟨fun f => subsetExtension (LayerRegimeFreeAllowed profiles regimes f) (rows f),
    fun _ _ edge => edge.1⟩

theorem regime_matrix_source_rows_inverse (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) (matrix : LayerRegimeFreeMatrix profiles regimes) :
    regimeSourceRowsToMatrix profiles regimes (regimeMatrixToSourceRows profiles regimes matrix) = matrix := by
  apply Subtype.ext
  funext f
  exact subset_extension_restriction (matrix.property f)

theorem regime_source_rows_matrix_inverse (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) (rows : LayerRegimeSourceRows profiles regimes) :
    regimeMatrixToSourceRows profiles regimes (regimeSourceRowsToMatrix profiles regimes rows) = rows := by
  funext f
  exact subset_restriction_extension (LayerRegimeFreeAllowed profiles regimes f) (rows f)

def layerRegimeMatrixSourceRowLabels (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) :
    LabelIso (LayerRegimeFreeMatrix profiles regimes) (LayerRegimeSourceRows profiles regimes) where
  forward := regimeMatrixToSourceRows profiles regimes
  backward := regimeSourceRowsToMatrix profiles regimes
  left_inverse := regime_matrix_source_rows_inverse profiles regimes
  right_inverse := regime_source_rows_matrix_inverse profiles regimes

theorem layer_regime_source_rows_weighted_sum (frees : FiniteListing F) (vertices : FiniteListing V)
    (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime)
    (weight : LayerRegimeFreeMatrix profiles regimes → Int) :
    ((layerRegimeFreeMatrixListing frees vertices profiles regimes).elements.map weight).sum =
      ((layerRegimeSourceRowsListing frees vertices profiles regimes).elements.map (fun rows =>
        weight (regimeSourceRowsToMatrix profiles regimes rows))).sum := by
  apply weighted_sum_relabel_integer _ _ (layerRegimeMatrixSourceRowLabels profiles regimes)
  intro matrix
  change weight matrix = weight (regimeSourceRowsToMatrix profiles regimes
    (regimeMatrixToSourceRows profiles regimes matrix))
  rw [regime_matrix_source_rows_inverse]

/-- Literal incoming columns are reindexed as independent source rows.
The arbitrary weight can inspect every edge, direct bit and degree key. -/
theorem layer_regime_configuration_source_rows_sum (frees : FiniteListing F) (vertices : FiniteListing V)
    (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled profiles regimes)
    (firstEmpty : ∀ v, regimes v = .first → ∀ c, ¬ (profiles v).forced c)
    (weight : LayerIncomingConfiguration profiles → Int) :
    ((layerRegimeConfigurationListing vertices frees profiles regimes).elements.map
      (fun config => weight config.val)).sum =
      ((layerRegimeSourceRowsListing frees vertices profiles regimes).elements.map (fun rows =>
        weight (freeMatrixToRegimeConfiguration profiles regimes enabled firstEmpty
          (regimeSourceRowsToMatrix profiles regimes rows)).val)).sum := by
  let matrixWeight := fun matrix : LayerRegimeFreeMatrix profiles regimes =>
    weight (freeMatrixToRegimeConfiguration profiles regimes enabled firstEmpty matrix).val
  have columns := layer_regime_matrix_weighted_sum frees vertices profiles regimes enabled firstEmpty matrixWeight
  have same : ((layerRegimeConfigurationListing vertices frees profiles regimes).elements.map
      (fun config => matrixWeight (regimeConfigurationToFreeMatrix profiles regimes config))).sum =
      ((layerRegimeConfigurationListing vertices frees profiles regimes).elements.map
        (fun config => weight config.val)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro config _
    change weight (freeMatrixToRegimeConfiguration profiles regimes enabled firstEmpty
      (regimeConfigurationToFreeMatrix profiles regimes config)).val = weight config.val
    rw [regime_configuration_matrix_inverse]
  exact same.symm.trans (columns.trans
    (layer_regime_source_rows_weighted_sum frees vertices profiles regimes matrixWeight))

end ReducibleFlow.Formal

