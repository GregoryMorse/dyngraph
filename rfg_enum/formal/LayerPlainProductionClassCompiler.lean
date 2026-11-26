module
public import LayerPlainProductionSourceInputs
public import AnchorMassVectorAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

abbrev LayerPlainProductionClassRows (populations : Bool → Nat) (targets : Nat) (eligible : Bool) :=
  ∀ positive : Bool, LayerPlainPrunedRow (populations positive) targets positive eligible

def layerPlainProductionClassRowsListing (populations : Bool → Nat) (targets : Nat) (eligible : Bool) :
    FiniteListing (LayerPlainProductionClassRows populations targets eligible) :=
  computablePiListing boolListing
    (fun positive => numericPopulationRowListing (populations positive)
      (layerPlainProductionCellListing targets positive eligible))
    (fun positive => layerPlainPrunedRowFallback (populations positive) targets positive eligible)

def layerPlainProductionClassRowCount (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) (oldPositive : Bool)
    (cell : Bool × Bool) : Nat :=
  (layerPlainPrunedVector (populations oldPositive) targets oldPositive eligible (rows oldPositive) cell).val

def layerPlainProductionClassOutput (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) (positive : Bool) : Nat :=
  layerPlainProductionClassRowCount populations targets eligible rows false (positive, false) +
    layerPlainProductionClassRowCount populations targets eligible rows false (positive, true) +
    layerPlainProductionClassRowCount populations targets eligible rows true (positive, false) +
    layerPlainProductionClassRowCount populations targets eligible rows true (positive, true)

def layerPlainProductionClassReturnIncrement (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) : Nat :=
  layerPlainProductionClassRowCount populations targets eligible rows false (false, true) +
    layerPlainProductionClassRowCount populations targets eligible rows false (true, true) +
    layerPlainProductionClassRowCount populations targets eligible rows true (false, true) +
    layerPlainProductionClassRowCount populations targets eligible rows true (true, true)

def layerPlainProductionClassCoefficient (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) : Nat :=
  (boolListing.elements.map (fun positive =>
    layerPlainPrunedRowCoefficient (populations positive) targets positive eligible (rows positive))).prod

abbrev LayerPlainProductionClassKey := List (Bool × Nat) × Nat

def layerPlainProductionClassOutputKey (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) : LayerPlainProductionClassKey :=
  (layerPlainProductionClassList (layerPlainProductionClassOutput populations targets eligible rows),
    layerPlainProductionClassReturnIncrement populations targets eligible rows)

theorem layer_plain_production_class_row_total (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) (positive : Bool) :
    (layerOutgoingCellClasses.elements.map
      (layerPlainProductionClassRowCount populations targets eligible rows positive)).sum = populations positive :=
  (layerPlainPrunedRowExtend (populations positive) targets positive eligible (rows positive)).val.property

theorem layer_plain_production_class_output_total (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (rows : LayerPlainProductionClassRows populations targets eligible) :
    layerPlainProductionClassOutput populations targets eligible rows false +
      layerPlainProductionClassOutput populations targets eligible rows true =
        populations false + populations true := by
  have zero := layer_plain_production_class_row_total populations targets eligible rows false
  have one := layer_plain_production_class_row_total populations targets eligible rows true
  simp only [layerOutgoingCellClasses, productListing, listProduct, boolListing,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, List.nil_append, List.cons_append, List.sum_cons, List.sum_nil] at zero one
  unfold layerPlainProductionClassOutput
  omega

/-- The plain _cls technology cells and sequential multinomials,
with each emitted class canonically merged before further use. -/
def layerPlainProductionClassRawTable (populations : Bool → Nat) (targets : Nat) (eligible : Bool) :
    FiniteWeightedTable LayerPlainProductionClassKey :=
  (layerPlainProductionClassRowsListing populations targets eligible).elements.map (fun rows =>
    (layerPlainProductionClassOutputKey populations targets eligible rows,
      (layerPlainProductionClassCoefficient populations targets eligible rows : Int)))

def layerPlainProductionClassTable (populations : Bool → Nat) (targets : Nat) (eligible : Bool) :
    FiniteWeightedTable LayerPlainProductionClassKey :=
  weightedTableCompact (layerPlainProductionClassRawTable populations targets eligible)

theorem layer_plain_production_class_table_observation (populations : Bool → Nat) (targets : Nat)
    (eligible : Bool) (observe : LayerPlainProductionClassKey → Int) :
    weightedTableObservation (layerPlainProductionClassTable populations targets eligible) observe =
      ((layerPlainProductionClassRowsListing populations targets eligible).elements.map (fun rows =>
        (layerPlainProductionClassCoefficient populations targets eligible rows : Int) *
          observe (layerPlainProductionClassOutputKey populations targets eligible rows))).sum := by
  rw [layerPlainProductionClassTable, weighted_table_compact_observation]
  simp only [layerPlainProductionClassRawTable, weightedTableObservation, List.map_map]
  rfl

def layerPlainProductionBothClassKey (previous older : LayerPlainProductionClassKey) :
    LayerPlainProductionClassKey :=
  (layerPlainProductionMergeClasses previous.fst older.fst, previous.snd + older.snd)

theorem layer_plain_production_both_class_key_vectors (first second : Bool → Nat)
    (firstReturn secondReturn : Nat) :
    layerPlainProductionBothClassKey (layerPlainProductionClassList first, firstReturn)
      (layerPlainProductionClassList second, secondReturn) =
        (layerPlainProductionClassList (fun positive => first positive + second positive),
          firstReturn + secondReturn) := by
  simp only [layerPlainProductionBothClassKey, layer_plain_production_merge_vectors]

abbrev LayerPlainProductionBothRows (previous older : Bool → Nat) (previousTargets olderTargets : Nat)
    (previousReturn olderReturn : Bool) :=
  LayerPlainProductionClassRows previous previousTargets previousReturn ×
    LayerPlainProductionClassRows older olderTargets olderReturn

def layerPlainProductionBothRowsListing (previous older : Bool → Nat) (previousTargets olderTargets : Nat)
    (previousReturn olderReturn : Bool) :
    FiniteListing (LayerPlainProductionBothRows previous older previousTargets olderTargets previousReturn olderReturn) :=
  productListing (layerPlainProductionClassRowsListing previous previousTargets previousReturn)
    (layerPlainProductionClassRowsListing older olderTargets olderReturn)

/-- The literal joint class merge and return-shot addition of _both_cls.
Weights are multiplied before equal output keys are coalesced. -/
def layerPlainProductionBothRawTable (previous older : Bool → Nat) (previousTargets olderTargets : Nat)
    (previousReturn olderReturn : Bool) : FiniteWeightedTable LayerPlainProductionClassKey :=
  (layerPlainProductionBothRowsListing previous older previousTargets olderTargets previousReturn olderReturn).elements.map
    (fun rows =>
      (layerPlainProductionBothClassKey
        (layerPlainProductionClassOutputKey previous previousTargets previousReturn rows.fst)
        (layerPlainProductionClassOutputKey older olderTargets olderReturn rows.snd),
        ((layerPlainProductionClassCoefficient previous previousTargets previousReturn rows.fst *
          layerPlainProductionClassCoefficient older olderTargets olderReturn rows.snd : Nat) : Int)))

def layerPlainProductionBothTable (previous older : Bool → Nat) (previousTargets olderTargets : Nat)
    (previousReturn olderReturn : Bool) : FiniteWeightedTable LayerPlainProductionClassKey :=
  weightedTableCompact (layerPlainProductionBothRawTable previous older previousTargets olderTargets previousReturn olderReturn)

theorem layer_plain_production_both_table_observation (previous older : Bool → Nat)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool)
    (observe : LayerPlainProductionClassKey → Int) :
    weightedTableObservation
      (layerPlainProductionBothTable previous older previousTargets olderTargets previousReturn olderReturn) observe =
        ((layerPlainProductionBothRowsListing previous older previousTargets olderTargets previousReturn olderReturn).elements.map
          (fun rows =>
            ((layerPlainProductionClassCoefficient previous previousTargets previousReturn rows.fst *
              layerPlainProductionClassCoefficient older olderTargets olderReturn rows.snd : Nat) : Int) *
                observe (layerPlainProductionBothClassKey
                  (layerPlainProductionClassOutputKey previous previousTargets previousReturn rows.fst)
                  (layerPlainProductionClassOutputKey older olderTargets olderReturn rows.snd)))).sum := by
  rw [layerPlainProductionBothTable, weighted_table_compact_observation]
  simp only [layerPlainProductionBothRawTable, weightedTableObservation, List.map_map]
  rfl

theorem layer_plain_production_both_table_nested (previous older : Bool → Nat)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool)
    (observe : LayerPlainProductionClassKey → Int) :
    weightedTableObservation
      (layerPlainProductionBothTable previous older previousTargets olderTargets previousReturn olderReturn) observe =
        ((layerPlainProductionClassRowsListing previous previousTargets previousReturn).elements.map (fun prev =>
          ((layerPlainProductionClassRowsListing older olderTargets olderReturn).elements.map (fun old =>
            ((layerPlainProductionClassCoefficient previous previousTargets previousReturn prev *
              layerPlainProductionClassCoefficient older olderTargets olderReturn old : Nat) : Int) *
                observe (layerPlainProductionBothClassKey
                  (layerPlainProductionClassOutputKey previous previousTargets previousReturn prev)
                  (layerPlainProductionClassOutputKey older olderTargets olderReturn old)))).sum)).sum := by
  rw [layer_plain_production_both_table_observation]
  exact weighted_product_sum_integer
    (layerPlainProductionClassRowsListing previous previousTargets previousReturn)
    (layerPlainProductionClassRowsListing older olderTargets olderReturn) _

theorem layer_plain_production_both_table_lookup (previous older : Bool → Nat)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool)
    (key : LayerPlainProductionClassKey) :
    weightedTableLookup
      (layerPlainProductionBothTable previous older previousTargets olderTargets previousReturn olderReturn) key =
        weightedTableLookup
          (layerPlainProductionBothRawTable previous older previousTargets olderTargets previousReturn olderReturn) key :=
  weighted_table_compact_lookup _ key

def layerPlainProductionBothCacheTable (cache : LayerPlainProductionCacheData C) (summary : LayerPlainRegimeSummary) :
    FiniteWeightedTable LayerPlainProductionClassKey :=
  layerPlainProductionBothTable (fun positive => if positive then 0 else cache.previousPhysical)
    cache.olderPhysical summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn

end ReducibleFlow.Formal

