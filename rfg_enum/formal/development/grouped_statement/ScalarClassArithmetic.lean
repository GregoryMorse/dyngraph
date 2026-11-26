module
public import ScalarPacketArithmetic

/-! Outgoing arithmetic uses its two actual population counts and return
increment directly. Sorted sparse class lists are not part of the formula. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u
set_option maxHeartbeats 0

/-- Both complete four-cell rows, observed by their population vector and
independent total return shots. Unsupported cells have zero weight. -/
def scalarClassVectorMass (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (observe : (Bool → Nat) → Nat → Int) : Int :=
  letI := scalar_four_rows_finite (populations false)
  letI := scalar_four_rows_finite (populations true)
  populationSum (fun first : NumericPopulationRow (populations false) scalarCells =>
    populationSum (fun second : NumericPopulationRow (populations true) scalarCells =>
      ((scalarFourRowCoefficient (populations false) targets false eligible first *
        scalarFourRowCoefficient (populations true) targets true eligible second : Nat) : Int) *
      let counts := scalarPairCounts first.val second.val
      observe (fun positive => counts false (positive,false)+counts false (positive,true)+
        counts true (positive,false)+counts true (positive,true))
        (counts false (false,true)+counts false (true,true)+counts true (false,true)+counts true (true,true))))

theorem scalar_class_vector_native populations targets eligible observe :
    scalarClassVectorMass populations targets eligible observe=
      scalarDenseClassMass populations targets eligible (fun key =>
        observe (fun positive => layerPlainProductionClassLookup key.fst positive) key.snd) := by
  simp only [scalarClassVectorMass,scalarDenseClassMass,scalarDenseClassKey,
    layer_plain_production_class_lookup,scalar_cells_native]
  rfl

/-- Previous and older populations are combined by pointwise addition,
while all direct/shot coordinates retain their separate roles. -/
def scalarVectorClassStep {C : Type u} (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (lookup : ScalarPlainLookup C) (key : Nat×Nat×Bool) : Int :=
  scalarClassVectorMass (fun positive => if positive then 0 else cache.previousPhysical)
    summary.previousTargets summary.previousReturn (fun previous previousShot =>
      scalarClassVectorMass cache.olderPhysical summary.olderTargets summary.olderReturn (fun older olderShot =>
        layerPlainProductionShiftLookup (summary.direct,previousShot+olderShot,summary.returnDirect != 0) key
          (lookup (layerPlainProductionCacheNext cache chosen fresh (fun flag => previous flag+older flag) pickedReturn))))

theorem scalar_vector_class_step_native {C : Type u} (cache : LayerPlainProductionCacheData C)
    chosen fresh pickedReturn summary lookup key :
    scalarVectorClassStep cache chosen fresh pickedReturn summary lookup key=
      scalarClassStep cache chosen fresh pickedReturn summary lookup key := by
  simp only [scalarVectorClassStep,scalarClassStep,scalarBothMass,scalarDenseBothMass,scalar_class_vector_native,
    layerPlainProductionClassTransition,layerPlainProductionBothClassKey,layerPlainProductionMergeClasses,
    layer_plain_production_class_lookup]

end ReducibleFlow.Statement
