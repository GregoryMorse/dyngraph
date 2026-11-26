module
public import LayerRefinedProductionActualSourceRows

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z q
variable {V : Type u} {W : Type w} {S : Type z} {T : Type q}

open Classical

/-- Separate actual previous/older source families feed the joint
numerical class compiler, including collisions between the two output
histograms. No fiber-constant future observation is assumed. -/
theorem layer_refined_production_actual_both_source_rows_table
    (previousSources : FiniteListing S) (olderSources : FiniteListing T)
    (previousTargets : FiniteListing V) (olderTargets : FiniteListing W)
    (previousTag : S → Nat × Bool) (olderTag : T → Nat × Bool)
    (previous older : LayerRefinedProductionClasses)
    (previousCounts : LayerRefinedProductionSourceCounts previousSources previousTag previous)
    (olderCounts : LayerRefinedProductionSourceCounts olderSources olderTag older)
    (previousReturn olderReturn : Bool) (observe : LayerRefinedPopulationObservation → Int) :
    ((productListing
      (layerRefinedProductionSourceRowsListing previousSources previousTargets previousTag previousReturn)
      (layerRefinedProductionSourceRowsListing olderSources olderTargets olderTag olderReturn)).elements.map
        (fun rows => observe (layerRefinedPopulationObservationAdd
          (layerRefinedProductionSourceRowsObservation previousSources previousTargets previousTag previousReturn rows.fst)
          (layerRefinedProductionSourceRowsObservation olderSources olderTargets olderTag olderReturn rows.snd)))).sum =
    weightedTableObservation
      (layerRefinedProductionBothClassesTable previous older
        previousTargets.elements.length olderTargets.elements.length previousReturn olderReturn)
      (fun key => observe (layerRefinedProductionInterpretClassKey key)) := by
  let previousLabels := layerRefinedProductionActualSourceRowsLabels
    previousSources previousTag previous previousCounts previousReturn (V := V)
  let olderLabels := layerRefinedProductionActualSourceRowsLabels
    olderSources olderTag older olderCounts olderReturn (V := W)
  let labels : LabelIso
      (LayerRefinedProductionSourceRows V previousTag previousReturn ×
        LayerRefinedProductionSourceRows W olderTag olderReturn)
      (LayerRefinedLiteralClassAssignments V previousReturn previous ×
        LayerRefinedLiteralClassAssignments W olderReturn older) := {
    forward := fun rows => (previousLabels.forward rows.fst, olderLabels.forward rows.snd)
    backward := fun rows => (previousLabels.backward rows.fst, olderLabels.backward rows.snd)
    left_inverse := fun rows => Prod.ext (previousLabels.left_inverse rows.fst) (olderLabels.left_inverse rows.snd)
    right_inverse := fun rows => Prod.ext (previousLabels.right_inverse rows.fst) (olderLabels.right_inverse rows.snd) }
  have transported := weighted_sum_relabel_integer
    (productListing
      (layerRefinedProductionSourceRowsListing previousSources previousTargets previousTag previousReturn)
      (layerRefinedProductionSourceRowsListing olderSources olderTargets olderTag olderReturn))
    (productListing
      (layerRefinedLiteralClassAssignmentsListing previousTargets previousReturn previous)
      (layerRefinedLiteralClassAssignmentsListing olderTargets olderReturn older)) labels
    (fun rows => observe (layerRefinedPopulationObservationAdd
      (layerRefinedProductionSourceRowsObservation previousSources previousTargets previousTag previousReturn rows.fst)
      (layerRefinedProductionSourceRowsObservation olderSources olderTargets olderTag olderReturn rows.snd)))
    (fun rows => observe (layerRefinedPopulationObservationAdd
      (layerRefinedLiteralClassObservation previousTargets previousReturn previous rows.fst)
      (layerRefinedLiteralClassObservation olderTargets olderReturn older rows.snd)))
    (fun rows => congrArg observe (by
      change layerRefinedPopulationObservationAdd
        (layerRefinedProductionSourceRowsObservation previousSources previousTargets previousTag previousReturn rows.fst)
        (layerRefinedProductionSourceRowsObservation olderSources olderTargets olderTag olderReturn rows.snd) =
        layerRefinedPopulationObservationAdd
          (layerRefinedLiteralClassObservation previousTargets previousReturn previous (previousLabels.forward rows.fst))
          (layerRefinedLiteralClassObservation olderTargets olderReturn older (olderLabels.forward rows.snd))
      rw [layer_refined_production_actual_source_rows_observation previousSources previousTargets
        previousTag previous previousCounts previousReturn rows.fst,
        layer_refined_production_actual_source_rows_observation olderSources olderTargets
        olderTag older olderCounts olderReturn rows.snd]))
  exact transported.trans (layer_refined_production_both_classes_literal_sum
    previousTargets olderTargets previousReturn olderReturn previous older observe)

end ReducibleFlow.Formal


