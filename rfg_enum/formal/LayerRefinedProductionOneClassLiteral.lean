module
public import LayerRefinedProductionPopulationObservations

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {S : Type w}

open Classical

abbrev LayerRefinedPopulationObservation := ((Nat × Bool) → Nat) × Nat

def layerRefinedProductionInterpretClassKey (key : LayerRefinedProductionClassKey) :
    LayerRefinedPopulationObservation := (layerRefinedProductionClassHistogram key.fst, key.snd)

noncomputable def layerRefinedCellAssignmentObservation (sources : FiniteListing S)
    (oldDegree targets : Nat) (oldShot eligible : Bool)
    (cells : S → LayerRefinedProductionDegreeCell targets oldShot eligible) :
    LayerRefinedPopulationObservation :=
  ((fun output => selectionSize sources.elements (fun source =>
      layerRefinedProductionDegreeCellClass oldDegree oldShot (cells source) = output)),
    (sources.elements.map (fun source => bitValue (cells source).val.snd)).sum)

theorem layer_refined_degree_assignment_interpretation (sources : FiniteListing S)
    (oldDegree targets : Nat) (oldShot eligible : Bool)
    (cells : S → LayerRefinedProductionDegreeCell targets oldShot eligible) :
    layerRefinedProductionInterpretClassKey
      (layerRefinedProductionDegreeVectorKey oldDegree sources.elements.length targets oldShot eligible
        (colorPopulationVector sources cells)) =
      layerRefinedCellAssignmentObservation sources oldDegree targets oldShot eligible cells :=
  Prod.ext (layer_refined_production_degree_vector_histogram sources oldDegree targets oldShot eligible cells)
    (layer_refined_production_degree_vector_shots sources targets oldShot eligible cells)

noncomputable def layerRefinedLiteralRowClass (targets : FiniteListing V)
    (oldDegree : Nat) (oldShot eligible : Bool)
    (row : LayerOutgoingRow V (layerRefinedProductionReturnEligible oldShot eligible)) : Nat × Bool :=
  (oldDegree + selectionSize targets.elements row.val.fst, oldShot || row.val.snd)

noncomputable def layerRefinedLiteralAssignmentObservation (sources : FiniteListing S)
    (targets : FiniteListing V) (oldDegree : Nat) (oldShot eligible : Bool)
    (rows : S → LayerOutgoingRow V (layerRefinedProductionReturnEligible oldShot eligible)) :
    LayerRefinedPopulationObservation :=
  ((fun output => selectionSize sources.elements (fun source =>
      layerRefinedLiteralRowClass targets oldDegree oldShot eligible (rows source) = output)),
    (sources.elements.map (fun source => bitValue (rows source).val.snd)).sum)

theorem layer_refined_literal_assignment_cell_observation (sources : FiniteListing S)
    (targets : FiniteListing V) (oldDegree : Nat) (oldShot eligible : Bool)
    (rows : S → LayerOutgoingRow V (layerRefinedProductionReturnEligible oldShot eligible)) :
    layerRefinedLiteralAssignmentObservation sources targets oldDegree oldShot eligible rows =
      layerRefinedCellAssignmentObservation sources oldDegree targets.elements.length oldShot eligible
        (fun source => layerRefinedOutgoingCellTag targets oldShot eligible (rows source)) := rfl

/-- The whole one-class numerical table counts all literal independent
edge subsets, with the exact physical histogram and emitted shots.
The observation can inspect both jointly and arbitrarily. -/
theorem layer_refined_production_one_class_literal_sum [DecidableEq S]
    (sources : FiniteListing S) (targets : FiniteListing V)
    (oldDegree : Nat) (oldShot eligible : Bool)
    (observe : LayerRefinedPopulationObservation → Int) :
    ((generalPiListing sources (fun _ => layerOutgoingRowListing targets
      (layerRefinedProductionReturnEligible oldShot eligible))).elements.map
        (fun rows => observe
          (layerRefinedLiteralAssignmentObservation sources targets oldDegree oldShot eligible rows))).sum =
      weightedTableObservation
        (layerRefinedProductionDegreeClassTable oldDegree sources.elements.length targets.elements.length oldShot eligible)
        (fun key => observe (layerRefinedProductionInterpretClassKey key)) := by
  have first := layer_refined_outgoing_assignments_cell_sum sources targets oldShot eligible
    (fun cells => observe (layerRefinedCellAssignmentObservation sources oldDegree
      targets.elements.length oldShot eligible cells))
  have numeric := layer_refined_production_degree_class_assignment_sum sources oldDegree
    targets.elements.length oldShot eligible
    (fun key => observe (layerRefinedProductionInterpretClassKey key))
  refine first.trans (Eq.trans ?_ numeric)
  apply congrArg List.sum
  apply List.map_congr_left
  intro cells _
  exact congrArg (fun result => (sources.elements.map (fun source =>
      (layerRefinedProductionDegreeCellWeight (cells source) : Int))).prod * observe result)
    (layer_refined_degree_assignment_interpretation sources oldDegree targets.elements.length
      oldShot eligible cells).symm

end ReducibleFlow.Formal

