module
public import LayerRefinedProductionPlainMarginal
public import LayerProductionSourceEvaluator

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerProductionSourceRefinedPlainMarginalQuery {cones frees : Nat}
    (input : LayerProductionSourceInput cones frees) (key : Nat × Nat × Bool) : Int :=
  if layerRefinedProductionPortalCheck (finListing cones) (layerProductionSourceForest input).val
      (layerProductionSourceAllowed input) = true then
    layerRefinedProductionPlainMarginalQuery (finListing cones) (layerProductionSourceForest input).val
      (layerProductionSourcePhysical input) input.returnLabel.isSome key
  else 0

theorem layer_production_source_refined_plain_marginal {cones frees : Nat}
    (input : LayerProductionSourceInput cones frees) (key : Nat × Nat × Bool) :
    layerProductionSourceRefinedPlainMarginalQuery input key = layerProductionSourcePlainQuery input key := by
  classical
  unfold layerProductionSourceRefinedPlainMarginalQuery layerProductionSourcePlainQuery layerPlainProductionFixedFocusQuery
  rw [layer_plain_production_masked_query_spec,
    ← layer_refined_production_portal_check_iff (finListing cones) (layerProductionSourceForest input).val
      (layerProductionSourceAllowed input)]
  by_cases accepted : layerRefinedProductionPortalCheck (finListing cones) (layerProductionSourceForest input).val
      (layerProductionSourceAllowed input) = true
  · rw [ite_eq_left accepted, ite_eq_left accepted,
      ite_eq_left (layer_production_focus_up_mask (layerProductionSourceForest input).val)]
    have marginal := layer_refined_production_memo_plain_marginal (finListing cones) (finListing frees)
      (layerProductionSourceForest input) input.returnLabel key
    rw [fin_listing_length] at marginal
    exact marginal
  · rw [ite_eq_right accepted, ite_eq_right accepted]

theorem layer_production_source_refined_plain_marginal_assembly {cones frees : Nat}
    (input : LayerProductionSourceInput cones frees) (key : Nat × Nat × Bool) :
    layerProductionSourceRefinedPlainMarginalQuery input key =
      fixedFocusAssemblyPlainTable (finListing cones) (finListing frees) (layerProductionSourceForest input)
        (fun vertex => layerProductionSourceAllowed input vertex = true) input.returnLabel key :=
  (layer_production_source_refined_plain_marginal input key).trans (layer_production_source_plain_query input key)

end ReducibleFlow.Formal

