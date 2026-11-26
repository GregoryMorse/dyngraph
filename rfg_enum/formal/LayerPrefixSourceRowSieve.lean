module
public import LayerRegimeSourceRows
public import LayerPrefixGraph

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_prefix_first_no_forced (plan : LayerPrefixPlan C F) (target : LayerPlacedNode plan)
    (first : (layerPrefixProfile plan target).first = true) :
    ∀ c, ¬ (layerPrefixProfile plan target).forced c := by
  have firstPosition : plan.position target.val = 1 := of_decide_eq_true first
  intro c forced
  have earlier := layer_prefix_forced_earlier plan target c forced
  omega

theorem layer_prefix_first_regime_no_forced (plan : LayerPrefixPlan C F)
    (regimes : LayerPlacedNode plan → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (layerPrefixProfile plan) regimes)
    (target : LayerPlacedNode plan) (first : regimes target = .first) :
    ∀ c, ¬ (layerPrefixProfile plan target).forced c := by
  have active := enabled target
  rw [first] at active
  exact layer_prefix_first_no_forced plan target active

/-- The first-regime feasibility side condition follows from the actual
prefix rank rules; no empty-forced-column assumption is added to the DP. -/
theorem layer_prefix_regime_source_rows_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (regimes : LayerPlacedNode plan → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (layerPrefixProfile plan) regimes)
    (weight : LayerIncomingConfiguration (layerPrefixProfile plan) → Int) :
    ((layerRegimeConfigurationListing (layerPlacedNodeListing cones frees plan) frees
      (layerPrefixProfile plan) regimes).elements.map (fun config => weight config.val)).sum =
      ((layerRegimeSourceRowsListing frees (layerPlacedNodeListing cones frees plan)
        (layerPrefixProfile plan) regimes).elements.map (fun rows =>
          weight (freeMatrixToRegimeConfiguration (layerPrefixProfile plan) regimes enabled
            (layer_prefix_first_regime_no_forced plan regimes enabled)
            (regimeSourceRowsToMatrix (layerPrefixProfile plan) regimes rows)).val)).sum :=
  layer_regime_configuration_source_rows_sum frees (layerPlacedNodeListing cones frees plan)
    (layerPrefixProfile plan) regimes enabled (layer_prefix_first_regime_no_forced plan regimes enabled) weight

/-- Exact signed source-row expansion of the independently specified
good prefix neighborhoods, with every edge/direct/return statistic retained. -/
theorem layer_prefix_enabled_source_row_sieve (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : LayerIncomingConfiguration (layerPrefixProfile plan) → Int) :
    ((layerEnabledRegimeAssignmentListing (layerPlacedNodeListing cones frees plan)
      (layerPrefixProfile plan)).elements.map (fun regimes =>
        layerRegimeAssignmentSign (layerPlacedNodeListing cones frees plan) regimes.val *
          ((layerRegimeSourceRowsListing frees (layerPlacedNodeListing cones frees plan)
            (layerPrefixProfile plan) regimes.val).elements.map (fun rows =>
              weight (freeMatrixToRegimeConfiguration (layerPrefixProfile plan) regimes.val regimes.property
                (layer_prefix_first_regime_no_forced plan regimes.val regimes.property)
                (regimeSourceRowsToMatrix (layerPrefixProfile plan) regimes.val rows)).val)).sum)).sum =
      ((layerGoodConfigurationListing (layerPlacedNodeListing cones frees plan) frees
        (layerPrefixProfile plan)).elements.map (fun config => weight config.val)).sum := by
  have original := layer_enabled_regime_weighted_sieve (layerPlacedNodeListing cones frees plan)
    frees (layerPrefixProfile plan) weight
  refine Eq.trans ?_ original
  apply congrArg List.sum
  apply List.map_congr_left
  intro regimes _
  exact congrArg (fun subtotal => layerRegimeAssignmentSign
    (layerPlacedNodeListing cones frees plan) regimes.val * subtotal)
    (layer_prefix_regime_source_rows_sum cones frees plan regimes.val regimes.property weight).symm

end ReducibleFlow.Formal

