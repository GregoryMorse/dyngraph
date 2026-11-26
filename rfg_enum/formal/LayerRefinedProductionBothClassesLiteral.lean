module
public import LayerRefinedProductionClassesLiteral

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

attribute [local irreducible] layerRefinedProductionDegreeClassTable

/-- The literal product specification has independent physical target
sets and return eligibility for the previous and older populations. -/
theorem layer_refined_production_both_classes_literal_sum
    (previousTargets : FiniteListing V) (olderTargets : FiniteListing W)
    (previousReturn olderReturn : Bool)
    (previous older : LayerRefinedProductionClasses)
    (observe : LayerRefinedPopulationObservation → Int) :
    ((productListing
      (layerRefinedLiteralClassAssignmentsListing previousTargets previousReturn previous)
      (layerRefinedLiteralClassAssignmentsListing olderTargets olderReturn older)).elements.map
        (fun rows => observe (layerRefinedPopulationObservationAdd
          (layerRefinedLiteralClassObservation previousTargets previousReturn previous rows.fst)
          (layerRefinedLiteralClassObservation olderTargets olderReturn older rows.snd)))).sum =
      weightedTableObservation
        (layerRefinedProductionBothClassesTable previous older
          previousTargets.elements.length olderTargets.elements.length previousReturn olderReturn)
        (fun key => observe (layerRefinedProductionInterpretClassKey key)) := by
  let previousListing := layerRefinedLiteralClassAssignmentsListing previousTargets previousReturn previous
  let olderListing := layerRefinedLiteralClassAssignmentsListing olderTargets olderReturn older
  let olderObserve := fun first : LayerRefinedPopulationObservation =>
    weightedTableObservation
      (layerRefinedProductionClassesTable olderTargets.elements.length olderReturn older)
      (fun second => observe (layerRefinedPopulationObservationAdd first
        (layerRefinedProductionInterpretClassKey second)))
  have split := weighted_product_sum_integer previousListing olderListing (fun rows =>
    observe (layerRefinedPopulationObservationAdd
      (layerRefinedLiteralClassObservation previousTargets previousReturn previous rows.fst)
      (layerRefinedLiteralClassObservation olderTargets olderReturn older rows.snd)))
  have inner : ∀ first,
      (olderListing.elements.map (fun second => observe (layerRefinedPopulationObservationAdd
        (layerRefinedLiteralClassObservation previousTargets previousReturn previous first)
        (layerRefinedLiteralClassObservation olderTargets olderReturn older second)))).sum =
      olderObserve (layerRefinedLiteralClassObservation previousTargets previousReturn previous first) := by
    intro first
    exact layer_refined_production_classes_literal_sum olderTargets olderReturn older
      (fun second => observe (layerRefinedPopulationObservationAdd
        (layerRefinedLiteralClassObservation previousTargets previousReturn previous first) second))
  have flattened := congrArg List.sum (List.map_congr_left
    (l := previousListing.elements) (fun first _ => inner first))
  have previousCount := layer_refined_production_classes_literal_sum previousTargets
    previousReturn previous olderObserve
  refine split.trans (flattened.trans (previousCount.trans ?_))
  rw [layer_refined_production_both_classes_observation]
  apply weighted_table_observation_congr
  intro first
  apply weighted_table_observation_congr
  intro second
  exact congrArg observe (layer_refined_production_join_interpretation first second).symm

end ReducibleFlow.Formal

