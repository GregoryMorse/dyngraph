module
public import LayerRefinedProductionCurrentCellBridge
public import NumericWeightedPopulationGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {S : Type w}

open Classical

noncomputable local instance (targets : Nat) (oldShot eligible : Bool) :
    DecidableEq (LayerRefinedProductionDegreeCell targets oldShot eligible) :=
  Classical.typeDecidableEq _

noncomputable def layerRefinedOutgoingCellTag (targets : FiniteListing V)
    (oldShot eligible : Bool)
    (row : LayerOutgoingRow V (layerRefinedProductionReturnEligible oldShot eligible)) :
    LayerRefinedProductionDegreeCell targets.elements.length oldShot eligible := by
  refine ⟨layerOutgoingDegreeRowTag targets row, ?_⟩
  intro shooting
  have effective := row.property shooting
  cases oldShot <;> cases eligible <;>
    simp [layerRefinedProductionReturnEligible] at effective ⊢

noncomputable def layerRefinedOutgoingCellFiberLabels (targets : FiniteListing V)
    (oldShot eligible : Bool)
    (cell : LayerRefinedProductionDegreeCell targets.elements.length oldShot eligible) :
    LabelIso (TagFiber (layerRefinedOutgoingCellTag targets oldShot eligible) cell)
      (LayerOutgoingDegreeCell targets cell.val.fst.val
        (layerRefinedProductionReturnEligible oldShot eligible) cell.val.snd) where
  forward choice := ⟨choice.val.val,
    congrArg (fun output => output.val.fst.val) choice.property,
    congrArg (fun output => output.val.snd) choice.property, choice.val.property⟩
  backward choice := ⟨⟨choice.val, choice.property.2.2⟩,
    Subtype.ext (Prod.ext (Fin.ext choice.property.1) choice.property.2.1)⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem layer_refined_outgoing_cell_fiber_count (targets : FiniteListing V)
    (oldShot eligible : Bool)
    (cell : LayerRefinedProductionDegreeCell targets.elements.length oldShot eligible) :
    finiteCardinality ⟨tagFiberListing
      (layerOutgoingRowListing targets (layerRefinedProductionReturnEligible oldShot eligible))
      (layerRefinedOutgoingCellTag targets oldShot eligible) cell⟩ =
      layerRefinedProductionDegreeCellWeight cell := by
  let labels := layerRefinedOutgoingCellFiberLabels targets oldShot eligible cell
  rw [cardinality_bijection _ ⟨layerOutgoingDegreeCellListing targets cell.val.fst.val
    (layerRefinedProductionReturnEligible oldShot eligible) cell.val.snd⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse]
  rw [layer_outgoing_degree_cell_count]
  have permitted : cell.val.snd = true →
      layerRefinedProductionReturnEligible oldShot eligible = true := by
    intro shooting
    obtain ⟨oldFalse, allowed⟩ := cell.property shooting
    simp [layerRefinedProductionReturnEligible, oldFalse, allowed]
  rw [if_pos permitted]
  rfl

theorem layer_refined_outgoing_cell_multiplicity (targets : FiniteListing V)
    (oldShot eligible : Bool)
    (cell : LayerRefinedProductionDegreeCell targets.elements.length oldShot eligible) :
    ((layerOutgoingRowListing targets (layerRefinedProductionReturnEligible oldShot eligible)).elements.map
      (fun row => if layerRefinedOutgoingCellTag targets oldShot eligible row = cell
        then (1 : Int) else 0)).sum =
      (layerRefinedProductionDegreeCellWeight cell : Int) := by
  rw [sum_map_indicator_filter_integer, Int.mul_one]
  change (selectionSize
    (layerOutgoingRowListing targets (layerRefinedProductionReturnEligible oldShot eligible)).elements
    (fun row => layerRefinedOutgoingCellTag targets oldShot eligible row = cell) : Int) = _
  rw [← selection_size_listing]
  have counted := layer_refined_outgoing_cell_fiber_count targets oldShot eligible cell
  rw [cardinality_from_listing _ (tagFiberListing
    (layerOutgoingRowListing targets (layerRefinedProductionReturnEligible oldShot eligible))
    (layerRefinedOutgoingCellTag targets oldShot eligible) cell)] at counted
  exact congrArg (fun count : Nat => (count : Int)) counted

theorem layer_refined_outgoing_cell_weighted_sum (targets : FiniteListing V)
    (oldShot eligible : Bool)
    (observe : LayerRefinedProductionDegreeCell targets.elements.length oldShot eligible → Int) :
    ((layerOutgoingRowListing targets (layerRefinedProductionReturnEligible oldShot eligible)).elements.map
      (fun row => observe (layerRefinedOutgoingCellTag targets oldShot eligible row))).sum =
      ((layerRefinedProductionDegreeCellListing targets.elements.length oldShot eligible).elements.map
        (fun cell => (layerRefinedProductionDegreeCellWeight cell : Int) * observe cell)).sum := by
  have grouped := weighted_tag_grouping_integer
    (layerOutgoingRowListing targets (layerRefinedProductionReturnEligible oldShot eligible)).elements
    (layerRefinedProductionDegreeCellListing targets.elements.length oldShot eligible)
    (layerRefinedOutgoingCellTag targets oldShot eligible) (fun _ => (1 : Int)) observe
  simp only [Int.one_mul] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro cell _
  exact congrArg (fun coefficient : Int => coefficient * observe cell)
    (layer_refined_outgoing_cell_multiplicity targets oldShot eligible cell)

/-- Simultaneous conversion of every literal source subset into its
binomial-weighted degree/shot cell. The continuation is unrestricted. -/
theorem layer_refined_outgoing_assignments_cell_sum (sources : FiniteListing S)
    (targets : FiniteListing V) (oldShot eligible : Bool)
    (observe : (S → LayerRefinedProductionDegreeCell targets.elements.length oldShot eligible) → Int) :
    ((generalPiListing sources (fun _ => layerOutgoingRowListing targets
      (layerRefinedProductionReturnEligible oldShot eligible))).elements.map
        (fun rows => observe (fun source => layerRefinedOutgoingCellTag targets oldShot eligible (rows source)))).sum =
      ((generalPiListing sources (fun _ =>
        layerRefinedProductionDegreeCellListing targets.elements.length oldShot eligible)).elements.map
          (fun cells => (sources.elements.map (fun source =>
            (layerRefinedProductionDegreeCellWeight (cells source) : Int))).prod * observe cells)).sum := by
  have grouped := weighted_pi_tag_grouping_integer sources
    (fun _ => layerOutgoingRowListing targets (layerRefinedProductionReturnEligible oldShot eligible))
    (fun _ => layerRefinedProductionDegreeCellListing targets.elements.length oldShot eligible)
    (fun _ => layerRefinedOutgoingCellTag targets oldShot eligible) (fun _ _ => (1 : Int)) observe
  have units : (sources.elements.map (fun _ => (1 : Int))).prod = 1 := by
    induction sources.elements with
    | nil => rfl
    | cons head tail ih => simp [ih]
  simp only [units, Int.one_mul] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro cells _
  apply congrArg (fun coefficient => coefficient * observe cells)
  apply congrArg List.prod
  apply List.map_congr_left
  intro source _
  exact layer_refined_outgoing_cell_multiplicity targets oldShot eligible (cells source)

end ReducibleFlow.Formal

