module
public import LayerGlobalParameterSuccessor
public import LayerPlainClassRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- One enabled regime's complete contribution in Boolean source-class
matrix coordinates, before any cancellation or fresh-population grouping. -/
noncomputable def layerPlainRegimeMatrixBranch (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) : Int :=
  layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes *
    ((layerPlainClassMatrixListing frees plan selected.val old).elements.map (fun matrix =>
      (layerPlainClassMatrixCoefficient cones frees plan selected.val regimes old matrix : Int) *
        layerPlainClassMatrixFuture cones frees layers plan selected regimes old key matrix)).sum

/-- The corresponding degree-refined source-class matrix contribution. -/
noncomputable def layerRefinedRegimeMatrixBranch (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes *
    ((layerCounterDegreeMatrixListing cones frees plan selected.val old regimes).elements.map (fun matrix =>
      (layerCounterDegreeMatrixCoefficient cones frees plan selected.val old regimes matrix : Int) *
        layerCounterMatrixRefinedFuture cones frees layers plan selected old regimes key histogram matrix)).sum

/-- The weight sees every raw counter. Reindexing is valid separately
for each enabled signed regime, including the negative branches. -/
theorem layer_regime_branch_raw_rows (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (old : LayerTrackedValues F) (future : LayerTrackedValues F → Int) :
    ((layerRegimeConfigurationListing (layerNextTargetListing cones frees selected.val) frees
      (LayerNextProfiles plan selected.val) regimes).elements.map (fun config =>
        future (layerRawTrackedNext cones frees plan selected config.val old))).sum =
      ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
          future (layerRawTrackedNext cones frees plan selected
            (layerCurrentRowsConfiguration plan selected regimes enabled rows) old))).sum :=
  layer_regime_configuration_source_rows_sum frees (layerNextTargetListing cones frees selected.val)
    (LayerNextProfiles plan selected.val) regimes enabled
    (layer_next_first_regime_no_forced plan selected.val selected.property.1 selected.property.2.1 regimes enabled)
    (fun config => future (layerRawTrackedNext cones frees plan selected config old))

theorem layer_plain_regime_branch_matrix (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerPlainRegimeBranch cones frees layers plan selected regimes old key =
      layerPlainRegimeMatrixBranch cones frees layers plan selected regimes old key := by
  unfold layerPlainRegimeBranch layerPlainRegimeMatrixBranch
  apply congrArg (fun value => layerRegimeAssignmentSign
    (layerNextTargetListing cones frees selected.val) regimes * value)
  exact (layer_regime_branch_raw_rows cones frees plan selected regimes enabled old
    (fun next => layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected) next key)).trans
      ((layer_current_rows_plain_cells_future_sum cones frees layers plan selected regimes enabled old key).trans
        (layer_plain_class_matrix_sum cones frees layers plan selected regimes old key))

theorem layer_refined_regime_branch_matrix (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedRegimeBranch cones frees layers plan selected regimes old key histogram =
      layerRefinedRegimeMatrixBranch cones frees layers plan selected regimes old key histogram := by
  unfold layerRefinedRegimeBranch layerRefinedRegimeMatrixBranch
  apply congrArg (fun value => layerRegimeAssignmentSign
    (layerNextTargetListing cones frees selected.val) regimes * value)
  exact (layer_regime_branch_raw_rows cones frees plan selected regimes enabled old
    (fun next => layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected) next key histogram)).trans
      ((layer_current_rows_future_degree_tags_sum cones frees plan selected regimes enabled old
        (fun next => layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected) next key histogram)).trans
          (layer_counter_matrix_refined_sum cones frees layers plan selected old regimes key histogram))

end ReducibleFlow.Formal

