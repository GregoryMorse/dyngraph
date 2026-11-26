module
public import LayerPlainFutureState
public import LayerNextSourceRows

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- Literal counters extend to eligible columns before sieve cancellation.
Signed branches need not themselves be accepted configurations. -/
noncomputable def layerRawTrackedNext (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (config : LayerIncomingConfiguration (LayerNextProfiles plan selected.val))
    (old : LayerTrackedValues F) : LayerTrackedValues F where
  direct := old.direct + selectionSize (layerNextTargetListing cones frees selected.val).elements
    (fun target => (config target).val.direct = true)
  returnDirect := old.returnDirect + match plan.ret with
    | none => 0
    | some r => selectionSize (layerNextTargetListing cones frees selected.val).elements
        (fun target => target.val = .inr r ∧ (config target).val.direct = true)
  degree f := old.degree f + selectionSize (layerNextTargetListing cones frees selected.val).elements
    (fun target => LevelPhysicalNode plan.ret target.val ∧ (config target).val.freeSources f)
  returnShots f := old.returnShots f + match plan.ret with
    | none => 0
    | some r => selectionSize (layerNextTargetListing cones frees selected.val).elements
        (fun target => target.val = .inr r ∧ (config target).val.freeSources f)

theorem layer_raw_tracked_next_good (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (config : LayerGoodNextConfiguration plan selected.val) (old : LayerTrackedValues F) :
    layerRawTrackedNext cones frees plan selected config.val old =
      layerTrackedNext cones frees plan selected config old := rfl

noncomputable def layerNextSignedRowsSum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (weight : LayerIncomingConfiguration (LayerNextProfiles plan selected.val) → Int) : Int :=
  ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
    (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
      layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val *
        ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
          (LayerNextProfiles plan selected.val) regimes.val).elements.map (fun rows =>
            weight (freeMatrixToRegimeConfiguration (LayerNextProfiles plan selected.val)
              regimes.val regimes.property
              (layer_next_first_regime_no_forced plan selected.val selected.property.1
                selected.property.2.1 regimes.val regimes.property)
              (regimeSourceRowsToMatrix (LayerNextProfiles plan selected.val) regimes.val rows)).val)).sum)).sum

theorem layer_next_signed_rows_sum_good (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (weight : LayerIncomingConfiguration (LayerNextProfiles plan selected.val) → Int) :
    layerNextSignedRowsSum cones frees plan selected weight =
      ((layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val) frees
        (LayerNextProfiles plan selected.val)).elements.map (fun config => weight config.val)).sum :=
  layer_next_enabled_source_row_sieve cones frees plan selected.val selected.property.1
    selected.property.2.1 weight

noncomputable def layerFuturePlainSignedStep (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool) : Int :=
  layerNextSignedRowsSum cones frees plan selected (fun config =>
    layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected config value) key)

noncomputable def layerFutureRefinedSignedStep (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  layerNextSignedRowsSum cones frees plan selected (fun config =>
    layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected config value) key histogram)

theorem layer_future_plain_signed_step_good (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones frees layers plan selected value key =
      ((layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val) frees
        (LayerNextProfiles plan selected.val)).elements.map (fun config =>
          layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
            (layerTrackedNext cones frees plan selected config value) key)).sum := by
  unfold layerFuturePlainSignedStep
  rw [layer_next_signed_rows_sum_good]
  rfl

theorem layer_future_refined_signed_step_good (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedSignedStep cones frees layers plan selected value key histogram =
      ((layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val) frees
        (LayerNextProfiles plan selected.val)).elements.map (fun config =>
          layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
            (layerTrackedNext cones frees plan selected config value) key histogram)).sum := by
  unfold layerFutureRefinedSignedStep
  rw [layer_next_signed_rows_sum_good]
  rfl

/-- The source-row sieve now carries the complete future key weight,
not an assumed invariant or just the one-step configuration count. -/
theorem layer_future_plain_signed_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees (layers + 1) plan value key =
      ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
        layerFuturePlainSignedStep cones frees layers plan selected value key)).sum := by
  rw [layer_future_plain_table_successor]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact (layer_future_plain_signed_step_good cones frees layers plan selected value key).symm

theorem layer_future_refined_signed_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones frees (layers + 1) plan value key histogram =
      ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
        layerFutureRefinedSignedStep cones frees layers plan selected value key histogram)).sum := by
  rw [layer_future_refined_table_successor]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact (layer_future_refined_signed_step_good cones frees layers plan selected value key histogram).symm

end ReducibleFlow.Formal

