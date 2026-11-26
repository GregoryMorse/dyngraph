module
public import LayerFuturePopulationState
public import AnchorMassVectorAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F G : Type w}

open Classical

theorem layer_future_remaining_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) :
    layerPlacementRemaining (sumListing cones firstFrees) first.position =
      layerPlacementRemaining (sumListing cones secondFrees) second.position :=
  selection_size_marked_relabel _ _ (layerFreeNodeLabels labels) _ _
    (layer_cohort_state_unplaced labels first second same)

/-- Exact next-step recurrence of the independently enumerated concrete
future objects. The remaining compression is of these actual summands. -/
theorem layer_future_plain_table_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees (layers + 1) plan value key =
      ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
        ((layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val)
          frees (LayerNextProfiles plan selected.val)).elements.map (fun config =>
            layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
              (layerTrackedNext cones frees plan selected config value) key)).sum)).sum := by
  unfold layerFuturePlainTable
  change ((sigmaListing (layerNextSelectionListing cones frees plan) (fun selected =>
    productListing (layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val)
      frees (LayerNextProfiles plan selected.val))
      (layerFuturePathListing cones frees (layerSelectionSuccessor plan selected) layers))).elements.map
        (fun path => layerFuturePlainPathWeight cones frees (layers + 1) plan value key ⟨path.fst, path.snd⟩)).sum = _
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [weighted_product_sum_integer]
  rfl

theorem layer_future_refined_table_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones frees (layers + 1) plan value key histogram =
      ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
        ((layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val)
          frees (LayerNextProfiles plan selected.val)).elements.map (fun config =>
            layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
              (layerTrackedNext cones frees plan selected config value) key histogram)).sum)).sum := by
  unfold layerFutureRefinedTable
  change ((sigmaListing (layerNextSelectionListing cones frees plan) (fun selected =>
    productListing (layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val)
      frees (LayerNextProfiles plan selected.val))
      (layerFuturePathListing cones frees (layerSelectionSuccessor plan selected) layers))).elements.map
        (fun path => layerFutureRefinedPathWeight cones frees (layers + 1) plan value key histogram ⟨path.fst, path.snd⟩)).sum = _
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [weighted_product_sum_integer]
  rfl

theorem layer_future_path_listing_above_bound (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F)
    (tooMany : layerPlacementRemaining (sumListing cones frees) plan.position < layers) :
    (layerFuturePathListing cones frees plan layers).elements = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro path _
  have bound := layer_future_path_length_bound cones frees layers plan path
  omega

theorem layer_future_plain_table_above_bound (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (tooMany : layerPlacementRemaining (sumListing cones frees) plan.position < layers) :
    layerFuturePlainTable cones frees layers plan value key = 0 := by
  unfold layerFuturePlainTable
  rw [layer_future_path_listing_above_bound cones frees layers plan tooMany]
  rfl

theorem layer_future_refined_table_above_bound (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (tooMany : layerPlacementRemaining (sumListing cones frees) plan.position < layers) :
    layerFutureRefinedTable cones frees layers plan value key histogram = 0 := by
  unfold layerFutureRefinedTable
  rw [layer_future_path_listing_above_bound cones frees layers plan tooMany]
  rfl

noncomputable def layerFuturePlainBoundedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (bound : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool) : Int :=
  ((finListing (bound + 1)).elements.map (fun layers =>
    layerFuturePlainTable cones frees layers.val plan value key)).sum

noncomputable def layerFutureRefinedBoundedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (bound : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  ((finListing (bound + 1)).elements.map (fun layers =>
    layerFutureRefinedTable cones frees layers.val plan value key histogram)).sum

theorem layer_future_bounded_tables_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (bound : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFuturePlainBoundedTable cones firstFrees bound first firstValue key =
      layerFuturePlainBoundedTable cones secondFrees bound second secondValue key ∧
    layerFutureRefinedBoundedTable cones firstFrees bound first firstValue key histogram =
      layerFutureRefinedBoundedTable cones secondFrees bound second secondValue key histogram := by
  constructor
  · apply congrArg List.sum
    apply List.map_congr_left
    intro layers _
    exact layer_future_plain_table_transport cones firstFrees secondFrees labels layers.val
      first second same firstValue secondValue values key
  · apply congrArg List.sum
    apply List.map_congr_left
    intro layers _
    exact layer_future_refined_table_transport cones firstFrees secondFrees labels layers.val
      first second same firstValue secondValue values key histogram

/-- The cap is the proved maximum continuation length, not a heuristic
truncation. Every longer concrete future family is empty. -/
noncomputable def layerFuturePlainEvaluation (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool) : Int :=
  layerFuturePlainBoundedTable cones frees (layerPlacementRemaining (sumListing cones frees) plan.position)
    plan value key

noncomputable def layerFutureRefinedEvaluation (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  layerFutureRefinedBoundedTable cones frees (layerPlacementRemaining (sumListing cones frees) plan.position)
    plan value key histogram

theorem layer_future_complete_evaluations_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFuturePlainEvaluation cones firstFrees first firstValue key =
      layerFuturePlainEvaluation cones secondFrees second secondValue key ∧
    layerFutureRefinedEvaluation cones firstFrees first firstValue key histogram =
      layerFutureRefinedEvaluation cones secondFrees second secondValue key histogram := by
  unfold layerFuturePlainEvaluation layerFutureRefinedEvaluation
  rw [layer_future_remaining_transport cones firstFrees secondFrees labels first second same]
  exact layer_future_bounded_tables_transport cones firstFrees secondFrees labels _ first second
    same firstValue secondValue values key histogram

end ReducibleFlow.Formal

