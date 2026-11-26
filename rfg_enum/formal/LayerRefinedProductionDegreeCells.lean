module
public import ComputableSubtypeListing
public import LayerRefinedDegreeShotGuards
public import FiniteSubsetRealizations
public import FiniteWeightedTableBind

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w} {V : Type u}

def layerRefinedProductionReturnEligible (oldShot eligible : Bool) : Bool :=
  (!oldShot) && eligible

abbrev LayerRefinedProductionDegreeCell (targets : Nat) (oldShot eligible : Bool) :=
  {cell : Fin (targets + 1) × Bool //
    cell.snd = true → oldShot = false ∧ eligible = true}

/-- The cell alphabet uses only the proved target-count bound. There
is no fixed cap on the old degree or a search-selected class domain. -/
def layerRefinedProductionDegreeCellListing (targets : Nat) (oldShot eligible : Bool) :
    FiniteListing (LayerRefinedProductionDegreeCell targets oldShot eligible) :=
  computableSubtypeListing (productListing (finListing (targets + 1)) boolListing) _

def layerRefinedProductionDegreeCellClass (oldDegree : Nat) (oldShot : Bool)
    {targets : Nat} {eligible : Bool}
    (cell : LayerRefinedProductionDegreeCell targets oldShot eligible) : Nat × Bool :=
  (oldDegree + cell.val.fst.val, oldShot || cell.val.snd)

def layerRefinedProductionDegreeCellWeight {targets : Nat} {oldShot eligible : Bool}
    (cell : LayerRefinedProductionDegreeCell targets oldShot eligible) : Nat :=
  Binomial targets cell.val.fst.val

theorem layer_refined_production_cell_shot_add {targets : Nat} {oldShot eligible : Bool}
    (cell : LayerRefinedProductionDegreeCell targets oldShot eligible) :
    bitValue (oldShot || cell.val.snd) = bitValue oldShot + bitValue cell.val.snd := by
  have permitted := cell.property
  cases oldShot <;> cases bit : cell.val.snd <;> simp [bitValue]
  have contradiction := (permitted bit).1
  cases contradiction

theorem layer_refined_production_cell_weight_positive {targets : Nat}
    {oldShot eligible : Bool} (cell : LayerRefinedProductionDegreeCell targets oldShot eligible) :
    0 < layerRefinedProductionDegreeCellWeight cell :=
  (binomial_positive_iff_bounded _ _).mpr (Nat.le_of_lt_succ cell.val.fst.isLt)

/-- Numeric binomial cells count literal source subsets, including
the optional single return choice; their coefficient is exactly one
binomial, not a chosen representative's postulated multiplicity. -/
theorem layer_refined_production_cell_literal_coefficient (targets : FiniteListing V)
    (oldShot eligible : Bool)
    (cell : LayerRefinedProductionDegreeCell targets.elements.length oldShot eligible) :
    layerOutgoingDegreeCoefficient targets
      (layerRefinedProductionReturnEligible oldShot eligible) cell.val =
      layerRefinedProductionDegreeCellWeight cell := by
  have permitted : cell.val.snd = true →
      layerRefinedProductionReturnEligible oldShot eligible = true := by
    intro shooting
    obtain ⟨oldFalse, allowed⟩ := cell.property shooting
    simp [layerRefinedProductionReturnEligible, oldFalse, allowed]
  simp only [layerOutgoingDegreeCoefficient, if_pos permitted,
    layerRefinedProductionDegreeCellWeight]

abbrev LayerRefinedProductionDegreeRow (total targets : Nat) (oldShot eligible : Bool) :=
  NumericPopulationRow total (layerRefinedProductionDegreeCellListing targets oldShot eligible)

def layerRefinedProductionDegreeRows (total targets : Nat) (oldShot eligible : Bool) :
    FiniteListing (LayerRefinedProductionDegreeRow total targets oldShot eligible) :=
  numericPopulationRowListing total (layerRefinedProductionDegreeCellListing targets oldShot eligible)

def layerRefinedProductionDegreeRowWeight (total targets : Nat) (oldShot eligible : Bool)
    (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) : Nat :=
  numericSequentialMultinomial total
    (numericPopulationParts total (layerRefinedProductionDegreeCellListing targets oldShot eligible) row).val *
      ((layerRefinedProductionDegreeCellListing targets oldShot eligible).elements.map
        (fun cell => layerRefinedProductionDegreeCellWeight cell ^ (row.val cell).val)).prod

def layerRefinedProductionDegreeRowClasses (oldDegree : Nat) (total targets : Nat)
    (oldShot eligible : Bool) (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) :
    List ((Nat × Bool) × Nat) :=
  (layerRefinedProductionDegreeCellListing targets oldShot eligible).elements.map
    (fun cell => (layerRefinedProductionDegreeCellClass oldDegree oldShot cell, (row.val cell).val))

def layerRefinedProductionDegreeRowShots (total targets : Nat) (oldShot eligible : Bool)
    (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) : Nat :=
  ((layerRefinedProductionDegreeCellListing targets oldShot eligible).elements.map
    (fun cell => bitValue cell.val.snd * (row.val cell).val)).sum

theorem layer_refined_production_degree_row_total (oldDegree : Nat) (total targets : Nat)
    (oldShot eligible : Bool) (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) :
    ((layerRefinedProductionDegreeRowClasses oldDegree total targets oldShot eligible row).map Prod.snd).sum =
      total := by
  simp only [layerRefinedProductionDegreeRowClasses, List.map_map, Function.comp_def]
  exact row.property

theorem layer_refined_production_degree_row_shot_total (oldDegree : Nat) (total targets : Nat)
    (oldShot eligible : Bool) (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) :
    ((layerRefinedProductionDegreeRowClasses oldDegree total targets oldShot eligible row).map
      (fun entry => bitValue entry.fst.snd * entry.snd)).sum =
      bitValue oldShot * total + layerRefinedProductionDegreeRowShots total targets oldShot eligible row := by
  simp only [layerRefinedProductionDegreeRowClasses, List.map_map, Function.comp_def,
    layerRefinedProductionDegreeCellClass]
  have terms := congrArg List.sum (List.map_congr_left
    (l := (layerRefinedProductionDegreeCellListing targets oldShot eligible).elements)
    (fun cell _ => congrArg (fun bit => bit * (row.val cell).val)
      (layer_refined_production_cell_shot_add cell)))
  refine terms.trans ?_
  simp only [Nat.add_mul]
  rw [sum_map_add_weights, sum_map_mul_left, row.property]
  rfl

abbrev LayerRefinedProductionClassKey := List ((Nat × Bool) × Nat) × Nat

/-- A numerical one-class _cls expansion. Equal structural outcomes
are coalesced without altering any histogram-sensitive observation. -/
def layerRefinedProductionDegreeClassTable (oldDegree : Nat) (total targets : Nat)
    (oldShot eligible : Bool) : FiniteWeightedTable LayerRefinedProductionClassKey :=
  weightedTableCompact ((layerRefinedProductionDegreeRows total targets oldShot eligible).elements.map
    (fun row => ((layerRefinedProductionDegreeRowClasses oldDegree total targets oldShot eligible row,
      layerRefinedProductionDegreeRowShots total targets oldShot eligible row),
      (layerRefinedProductionDegreeRowWeight total targets oldShot eligible row : Int))))

theorem layer_refined_production_degree_class_table_observation
    (oldDegree : Nat) (total targets : Nat) (oldShot eligible : Bool)
    (observe : LayerRefinedProductionClassKey → Int) :
    weightedTableObservation
      (layerRefinedProductionDegreeClassTable oldDegree total targets oldShot eligible) observe =
      ((layerRefinedProductionDegreeRows total targets oldShot eligible).elements.map (fun row =>
        (layerRefinedProductionDegreeRowWeight total targets oldShot eligible row : Int) *
          observe (layerRefinedProductionDegreeRowClasses oldDegree total targets oldShot eligible row,
            layerRefinedProductionDegreeRowShots total targets oldShot eligible row))).sum := by
  rw [layerRefinedProductionDegreeClassTable, weighted_table_compact_observation]
  simp only [weightedTableObservation, List.map_map]
  rfl

end ReducibleFlow.Formal

