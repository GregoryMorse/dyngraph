module
public import LayerRefinedProductionOneClassLiteral

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

attribute [local irreducible] layerRefinedProductionDegreeClassTable

def layerRefinedPopulationObservationAdd (first second : LayerRefinedPopulationObservation) :
    LayerRefinedPopulationObservation :=
  ((fun output => first.fst output + second.fst output), first.snd + second.snd)

theorem layer_refined_production_join_interpretation
    (first second : LayerRefinedProductionClassKey) :
    layerRefinedProductionInterpretClassKey (layerRefinedProductionJoinClassKeys first second) =
      layerRefinedPopulationObservationAdd
        (layerRefinedProductionInterpretClassKey first) (layerRefinedProductionInterpretClassKey second) :=
  Prod.ext (layer_refined_production_histogram_append first.fst second.fst) rfl

/-- Literal source subsets grouped by the supplied old-class list.
This specification, not the numerical compiler, enumerates edges. -/
abbrev LayerRefinedLiteralClassAssignments (V : Type u) (eligible : Bool) :
    LayerRefinedProductionClasses → Type u
  | [] => PUnit
  | entry :: rest =>
    (Fin entry.snd → LayerOutgoingRow V
      (layerRefinedProductionReturnEligible entry.fst.snd eligible)) ×
        LayerRefinedLiteralClassAssignments V eligible rest

noncomputable def layerRefinedLiteralClassAssignmentsListing (targets : FiniteListing V)
    (eligible : Bool) : (classes : LayerRefinedProductionClasses) →
      FiniteListing (LayerRefinedLiteralClassAssignments V eligible classes)
  | [] => {
    elements := [PUnit.unit]
    nodup := by simp
    complete := by intro item; cases item; simp }
  | entry :: rest =>
    productListing (generalPiListing (finListing entry.snd) (fun _ =>
      layerOutgoingRowListing targets (layerRefinedProductionReturnEligible entry.fst.snd eligible)))
      (layerRefinedLiteralClassAssignmentsListing targets eligible rest)

noncomputable def layerRefinedLiteralClassObservation (targets : FiniteListing V)
    (eligible : Bool) : (classes : LayerRefinedProductionClasses) →
      LayerRefinedLiteralClassAssignments V eligible classes → LayerRefinedPopulationObservation
  | [], _ => (fun _ => 0, 0)
  | entry :: rest, rows =>
    layerRefinedPopulationObservationAdd
      (layerRefinedLiteralAssignmentObservation (finListing entry.snd) targets
        entry.fst.fst entry.fst.snd eligible rows.fst)
      (layerRefinedLiteralClassObservation targets eligible rest rows.snd)

/-- Exact all-class bridge. It permits arbitrary joint observations
of the complete final physical histogram and return-shot increment,
including collisions between outputs of different old classes. -/
theorem layer_refined_production_classes_raw_literal_sum
    (targets : FiniteListing V) (eligible : Bool) (classes : LayerRefinedProductionClasses)
    (observe : LayerRefinedPopulationObservation → Int) :
    ((layerRefinedLiteralClassAssignmentsListing targets eligible classes).elements.map (fun rows =>
      observe (layerRefinedLiteralClassObservation targets eligible classes rows))).sum =
      weightedTableObservation
        (layerRefinedProductionClassesRawTable targets.elements.length eligible classes)
        (fun key => observe (layerRefinedProductionInterpretClassKey key)) := by
  induction classes generalizing observe with
  | nil =>
    simp [layerRefinedLiteralClassAssignmentsListing, layerRefinedLiteralClassObservation,
      layerRefinedProductionClassesRawTable, weightedTableObservation,
      layerRefinedProductionInterpretClassKey]
    rfl
  | cons head tail ih =>
    let headListing := generalPiListing (finListing head.snd) (fun _ =>
      layerOutgoingRowListing targets (layerRefinedProductionReturnEligible head.fst.snd eligible))
    let tailListing := layerRefinedLiteralClassAssignmentsListing targets eligible tail
    let tailObserve := fun first : LayerRefinedPopulationObservation =>
      weightedTableObservation
        (layerRefinedProductionClassesRawTable targets.elements.length eligible tail)
        (fun second => observe (layerRefinedPopulationObservationAdd first
          (layerRefinedProductionInterpretClassKey second)))
    have split := weighted_product_sum_integer headListing tailListing (fun rows =>
      observe (layerRefinedPopulationObservationAdd
        (layerRefinedLiteralAssignmentObservation (finListing head.snd) targets
          head.fst.fst head.fst.snd eligible rows.fst)
        (layerRefinedLiteralClassObservation targets eligible tail rows.snd)))
    have inner : ∀ rows,
        (tailListing.elements.map (fun rest => observe (layerRefinedPopulationObservationAdd
          (layerRefinedLiteralAssignmentObservation (finListing head.snd) targets
            head.fst.fst head.fst.snd eligible rows)
          (layerRefinedLiteralClassObservation targets eligible tail rest)))).sum =
        tailObserve (layerRefinedLiteralAssignmentObservation (finListing head.snd) targets
          head.fst.fst head.fst.snd eligible rows) := by
      intro rows
      exact ih (fun second => observe (layerRefinedPopulationObservationAdd
        (layerRefinedLiteralAssignmentObservation (finListing head.snd) targets
          head.fst.fst head.fst.snd eligible rows) second))
    have flattened := congrArg List.sum (List.map_congr_left
      (l := headListing.elements) (fun rows _ => inner rows))
    have headCount := layer_refined_production_one_class_literal_sum
      (finListing head.snd) targets head.fst.fst head.fst.snd eligible tailObserve
    rw [fin_listing_length] at headCount
    refine split.trans (flattened.trans (headCount.trans ?_))
    rw [layerRefinedProductionClassesRawTable, weighted_table_bind_observation]
    apply weighted_table_observation_congr
    intro first
    rw [weighted_table_pushforward_observation]
    apply weighted_table_observation_congr
    intro second
    exact congrArg observe (layer_refined_production_join_interpretation first second).symm

theorem layer_refined_production_classes_literal_sum
    (targets : FiniteListing V) (eligible : Bool) (classes : LayerRefinedProductionClasses)
    (observe : LayerRefinedPopulationObservation → Int) :
    ((layerRefinedLiteralClassAssignmentsListing targets eligible classes).elements.map (fun rows =>
      observe (layerRefinedLiteralClassObservation targets eligible classes rows))).sum =
      weightedTableObservation (layerRefinedProductionClassesTable targets.elements.length eligible classes)
        (fun key => observe (layerRefinedProductionInterpretClassKey key)) := by
  rw [layer_refined_production_classes_table_observation]
  exact layer_refined_production_classes_raw_literal_sum targets eligible classes observe

end ReducibleFlow.Formal

