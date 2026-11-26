module
public import RefinedTransferArithmetic

/-! Complete four-cell class sums. Sparse implementation alphabets are
proved equal to these ordinary bounded populations, including zero rows. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u
set_option maxHeartbeats 0

def scalarPairCounts {zeroTotal oneTotal : Nat} (first : NumericPopulationVector zeroTotal (Bool×Bool))
    (second : NumericPopulationVector oneTotal (Bool×Bool)) (old : Bool) (cell : Bool×Bool) : Nat :=
  Bool.rec (first cell).val (second cell).val old

/-- Full positive/zero class populations and literal return-shot increment. -/
def scalarDenseClassKey (counts : Bool → Bool×Bool → Nat) : LayerPlainProductionClassKey :=
  (layerPlainProductionClassList (fun positive => counts false (positive,false) + counts false (positive,true) +
    counts true (positive,false) + counts true (positive,true)),
    counts false (false,true) + counts false (true,true) + counts true (false,true) + counts true (true,true))

/-- All correct-total four-cell rows for both old classes, with their exact
multinomial/technology weights. Unsupported cells contribute zero naturally. -/
def scalarDenseClassMass (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (observe : LayerPlainProductionClassKey → Int) : Int :=
  letI := refined_fresh_rows_finite (populations false)
  letI := refined_fresh_rows_finite (populations true)
  populationSum (fun first : NumericPopulationRow (populations false) layerOutgoingCellClasses =>
    populationSum (fun second : NumericPopulationRow (populations true) layerOutgoingCellClasses =>
      ((layerPlainFourRowCoefficient (populations false) targets false eligible first *
        layerPlainFourRowCoefficient (populations true) targets true eligible second : Nat) : Int) *
          observe (scalarDenseClassKey (scalarPairCounts first.val second.val))))

theorem scalar_sum_mul_left {A : Type} (items : List A) (factor : Int) (value : A → Int) :
    (items.map (fun a => factor*value a)).sum=factor*(items.map value).sum := by
  induction items with
  | nil => simp only [List.map_nil,List.sum_nil,Int.mul_zero]
  | cons a rest ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

def scalarPrunedPairLabels (populations : Bool → Nat) (targets : Nat) (eligible : Bool) :
    LabelIso (LayerPlainProductionClassRows populations targets eligible)
      (LayerPlainPrunedRow (populations false) targets false eligible ×
        LayerPlainPrunedRow (populations true) targets true eligible) where
  forward := fun rows => (rows false,rows true)
  backward := fun pair old => Bool.rec
    (motive := fun flag => LayerPlainPrunedRow (populations flag) targets flag eligible) pair.fst pair.snd old
  left_inverse := fun rows => funext (fun old => by cases old <;> rfl)
  right_inverse := fun _ => rfl

theorem scalar_dense_class_pruned_sum (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (observe : LayerPlainProductionClassKey → Int) :
    scalarDenseClassMass populations targets eligible observe=
      ((layerPlainProductionClassRowsListing populations targets eligible).elements.map (fun rows =>
        (layerPlainProductionClassCoefficient populations targets eligible rows : Int) *
          observe (layerPlainProductionClassOutputKey populations targets eligible rows))).sum := by
  let fullZero := numericPopulationRowListing (populations false) layerOutgoingCellClasses
  let fullOne := numericPopulationRowListing (populations true) layerOutgoingCellClasses
  let prunedZero := numericPopulationRowListing (populations false) (layerPlainProductionCellListing targets false eligible)
  let prunedOne := numericPopulationRowListing (populations true) (layerPlainProductionCellListing targets true eligible)
  let value := fun (first : NumericPopulationVector (populations false) (Bool×Bool))
    (second : NumericPopulationVector (populations true) (Bool×Bool)) =>
      observe (scalarDenseClassKey (scalarPairCounts first second))
  have inner (first : NumericPopulationVector (populations false) (Bool×Bool)) :=
    layer_plain_pruned_row_weighted_sum (populations true) targets true eligible (value first)
  have outer := layer_plain_pruned_row_weighted_sum (populations false) targets false eligible
    (fun first => (prunedOne.elements.map (fun second =>
      (layerPlainPrunedRowCoefficient (populations true) targets true eligible second : Int) *
        value first (layerPlainPrunedVector (populations true) targets true eligible second))).sum)
  letI := refined_fresh_rows_finite (populations false)
  letI := refined_fresh_rows_finite (populations true)
  unfold scalarDenseClassMass
  rw [listing_sum fullZero]
  simp only [listing_sum fullOne]
  have each (first : NumericPopulationRow (populations false) layerOutgoingCellClasses) :
      (fullOne.elements.map (fun second =>
        ((layerPlainFourRowCoefficient (populations false) targets false eligible first *
          layerPlainFourRowCoefficient (populations true) targets true eligible second : Nat) : Int) *
            value first.val second.val)).sum=
      (layerPlainFourRowCoefficient (populations false) targets false eligible first : Int) *
        (prunedOne.elements.map (fun second =>
          (layerPlainPrunedRowCoefficient (populations true) targets true eligible second : Int) *
            value first.val (layerPlainPrunedVector (populations true) targets true eligible second))).sum := by
    simp only [Int.natCast_mul,Int.mul_assoc]
    rw [scalar_sum_mul_left]
    exact congrArg (fun result => (layerPlainFourRowCoefficient (populations false) targets false eligible first : Int)*result)
      (inner first.val)
  change (fullZero.elements.map (fun first =>
    (fullOne.elements.map (fun second =>
      ((layerPlainFourRowCoefficient (populations false) targets false eligible first *
        layerPlainFourRowCoefficient (populations true) targets true eligible second : Nat) : Int) *
          value first.val second.val)).sum)).sum=_
  simp only [each]
  rw [outer]
  have reindexed := weighted_sum_relabel_integer
    (layerPlainProductionClassRowsListing populations targets eligible)
    (productListing prunedZero prunedOne) (scalarPrunedPairLabels populations targets eligible)
    (fun rows => (layerPlainProductionClassCoefficient populations targets eligible rows : Int) *
      observe (layerPlainProductionClassOutputKey populations targets eligible rows))
    (fun pair =>
      ((layerPlainPrunedRowCoefficient (populations false) targets false eligible pair.fst *
        layerPlainPrunedRowCoefficient (populations true) targets true eligible pair.snd : Nat) : Int) *
          value (layerPlainPrunedVector (populations false) targets false eligible pair.fst)
            (layerPlainPrunedVector (populations true) targets true eligible pair.snd)) (by
      intro rows
      simp only [layerPlainProductionClassCoefficient,boolListing,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,Nat.mul_one]
      rfl)
  rw [reindexed,weighted_product_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro first _
  rw [← scalar_sum_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro second _
  simp only [Int.natCast_mul,Int.mul_assoc]

theorem scalar_dense_class_native (populations : Bool → Nat) (targets : Nat) (eligible : Bool)
    (observe : LayerPlainProductionClassKey → Int) :
    scalarDenseClassMass populations targets eligible observe=
      weightedTableObservation (layerPlainProductionClassTable populations targets eligible) observe :=
  (scalar_dense_class_pruned_sum populations targets eligible observe).trans
    (layer_plain_production_class_table_observation populations targets eligible observe).symm

/-- Previous and older classes remain independent until their full output
keys are combined. Both complete four-cell populations are summed. -/
def scalarDenseBothMass {C : Type u} (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary) (observe : LayerPlainProductionClassKey → Int) : Int :=
  scalarDenseClassMass (fun positive => if positive then 0 else cache.previousPhysical)
    summary.previousTargets summary.previousReturn (fun previous =>
      scalarDenseClassMass cache.olderPhysical summary.olderTargets summary.olderReturn (fun older =>
        observe (layerPlainProductionBothClassKey previous older)))

theorem scalar_dense_both_native {C : Type u} (cache : LayerPlainProductionCacheData C)
    (summary : LayerPlainRegimeSummary) (observe : LayerPlainProductionClassKey → Int) :
    scalarDenseBothMass cache summary observe=
      weightedTableObservation (layerPlainProductionBothCacheTable cache summary) observe := by
  unfold scalarDenseBothMass
  rw [scalar_dense_class_native,layer_plain_production_class_table_observation]
  simp only [scalar_dense_class_native,layer_plain_production_class_table_observation]
  rw [layerPlainProductionBothCacheTable,layer_plain_production_both_table_nested]
  apply congrArg List.sum
  apply List.map_congr_left
  intro previous _
  rw [← scalar_sum_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro older _
  simp only [Int.natCast_mul,Int.mul_assoc]

end ReducibleFlow.Statement
