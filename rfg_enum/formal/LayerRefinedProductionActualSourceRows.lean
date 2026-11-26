module
public import LayerRefinedProductionLiteralSourceRows

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {S : Type w}

open Classical

noncomputable def layerRefinedProductionActualSourceRowsLabels (sources : FiniteListing S)
    (tag : S → Nat × Bool) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts sources tag classes) (eligible : Bool) :
    LabelIso (LayerRefinedProductionSourceRows V tag eligible)
      (LayerRefinedLiteralClassAssignments V eligible classes) :=
  (layerRefinedProductionSourceRowsLabels
    (layerRefinedProductionSourceLabels sources tag classes counts).val
    tag (layerRefinedProductionClassSourceTag classes)
    (layerRefinedProductionSourceLabels sources tag classes counts).property eligible).trans
      (layerRefinedProductionLiteralSourceRowsLabels eligible classes)

/-- Constructed source fibers turn actual independent edge rows into
the recursive class word, preserving the complete joint observation. -/
theorem layer_refined_production_actual_source_rows_observation (sources : FiniteListing S)
    (targets : FiniteListing V) (tag : S → Nat × Bool) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts sources tag classes) (eligible : Bool)
    (rows : LayerRefinedProductionSourceRows V tag eligible) :
    layerRefinedProductionSourceRowsObservation sources targets tag eligible rows =
      layerRefinedLiteralClassObservation targets eligible classes
        ((layerRefinedProductionActualSourceRowsLabels sources tag classes counts eligible).forward rows) := by
  have actual := layer_refined_production_source_rows_observation sources
    (layerRefinedProductionClassSourceListing classes) targets
    (layerRefinedProductionSourceLabels sources tag classes counts).val
    tag (layerRefinedProductionClassSourceTag classes)
    (layerRefinedProductionSourceLabels sources tag classes counts).property eligible rows
  exact actual.trans (layer_refined_production_literal_source_rows_observation targets eligible classes _)

theorem layer_refined_production_actual_source_rows_literal_sum (sources : FiniteListing S)
    (targets : FiniteListing V) (tag : S → Nat × Bool) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts sources tag classes) (eligible : Bool)
    (observe : LayerRefinedPopulationObservation → Int) :
    ((layerRefinedProductionSourceRowsListing sources targets tag eligible).elements.map
      (fun rows => observe (layerRefinedProductionSourceRowsObservation sources targets tag eligible rows))).sum =
    ((layerRefinedLiteralClassAssignmentsListing targets eligible classes).elements.map
      (fun rows => observe (layerRefinedLiteralClassObservation targets eligible classes rows))).sum :=
  weighted_sum_relabel_integer _ _
    (layerRefinedProductionActualSourceRowsLabels sources tag classes counts eligible) _ _
    (fun rows => congrArg observe
      (layer_refined_production_actual_source_rows_observation sources targets tag classes counts eligible rows))

/-- The numerical class compiler counts all actual independent source
rows with their exact updated histogram and return-shot increment. -/
theorem layer_refined_production_actual_source_rows_table (sources : FiniteListing S)
    (targets : FiniteListing V) (tag : S → Nat × Bool) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts sources tag classes) (eligible : Bool)
    (observe : LayerRefinedPopulationObservation → Int) :
    ((layerRefinedProductionSourceRowsListing sources targets tag eligible).elements.map
      (fun rows => observe (layerRefinedProductionSourceRowsObservation sources targets tag eligible rows))).sum =
    weightedTableObservation
      (layerRefinedProductionClassesTable targets.elements.length eligible classes)
      (fun key => observe (layerRefinedProductionInterpretClassKey key)) :=
  (layer_refined_production_actual_source_rows_literal_sum sources targets tag classes counts eligible observe).trans
    (layer_refined_production_classes_literal_sum targets eligible classes observe)

end ReducibleFlow.Formal


