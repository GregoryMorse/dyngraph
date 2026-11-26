module
public import LayerPlainClassMatrices
public import LayerCounterMatrixRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- Mathematical descent of the continuation to Boolean class
matrices. This definition is not claimed to be an executable evaluator. -/
noncomputable def layerPlainClassMatrixFuture (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    LayerPlainClassMatrix frees plan selected.val old → Int :=
  functionFiberValue (layerPlainClassMatrix frees plan selected.val old)
    (fun cells => layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerCurrentPlainValues cones frees plan selected regimes old cells) key) 0

theorem layer_plain_class_matrix_realization (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (cells : F → Bool × Bool) :
    layerPlainClassMatrixFuture cones frees layers plan selected regimes old key
      (layerPlainClassMatrix frees plan selected.val old cells) =
      layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerCurrentPlainValues cones frees plan selected regimes old cells) key :=
  function_fiber_value_at _ _ 0 (fun first second same =>
    layer_plain_class_matrix_future cones frees layers plan selected regimes old first second same key) cells

/-- The actual plain continuation is weighted by exact Boolean old-class
multinomials and cell powers, not by an assumed matrix-constant oracle. -/
theorem layer_plain_class_matrix_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    ((generalPiListing frees (fun _ => layerOutgoingCellClasses)).elements.map (fun cells =>
      (frees.elements.map (fun f =>
        (layerCurrentPlainCellCoefficient cones frees plan selected.val regimes old f (cells f) : Int))).prod *
          layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
            (layerCurrentPlainValues cones frees plan selected regimes old cells) key)).sum =
      ((layerPlainClassMatrixListing frees plan selected.val old).elements.map (fun matrix =>
        (layerPlainClassMatrixCoefficient cones frees plan selected.val regimes old matrix : Int) *
          layerPlainClassMatrixFuture cones frees layers plan selected regimes old key matrix)).sum := by
  have grouped := layer_plain_class_matrix_weighted_sum cones frees plan selected.val regimes old
    (layerPlainClassMatrixFuture cones frees layers plan selected regimes old key)
  rw [← grouped]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cells _
  rw [layer_plain_class_matrix_realization]

noncomputable def layerNextPlainClassMatrixSum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) : Int :=
  ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
    (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
    layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val *
      ((layerPlainClassMatrixListing frees plan selected.val old).elements.map (fun matrix =>
        (layerPlainClassMatrixCoefficient cones frees plan selected.val regimes.val old matrix : Int) *
          layerPlainClassMatrixFuture cones frees layers plan selected regimes.val old key matrix)).sum)).sum

theorem layer_future_plain_class_matrix_step (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones frees layers plan selected old key =
      layerNextPlainClassMatrixSum cones frees layers plan selected old key := by
  rw [layer_future_plain_cells_step]
  unfold layerNextPlainCellsSum layerNextPlainClassMatrixSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro regimes _
  apply congrArg (fun value => layerRegimeAssignmentSign
    (layerNextTargetListing cones frees selected.val) regimes.val * value)
  exact layer_plain_class_matrix_sum cones frees layers plan selected regimes.val old key

/-- Full signed successor with Boolean old-source classes. The remaining
global fresh-selection and regime-histogram quotients are not hidden in
this statement: both are still enumerated literally. -/
theorem layer_future_plain_class_matrix_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees (layers + 1) plan old key =
      ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
        layerNextPlainClassMatrixSum cones frees layers plan selected old key)).sum := by
  rw [layer_future_plain_signed_successor]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact layer_future_plain_class_matrix_step cones frees layers plan selected old key

end ReducibleFlow.Formal

