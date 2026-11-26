module
public import PlainTransferPackages
public import LayerRefinedProductionPrunedMemoRoot
public import LayerRefinedProductionRootAssembly

/-! Ordinary finite composition sums for complete degree-class transfer.
These replace dictionary construction, not any numerical coefficient. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
set_option maxHeartbeats 0

theorem refined_degree_rows_finite (total targets : Nat) (oldShot eligible : Bool) :
    Finite (LayerRefinedProductionDegreeRow total targets oldShot eligible) := by
  let listing := layerRefinedProductionDegreeRows total targets oldShot eligible
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- A full row's sequential multinomial times every binomial technology-cell
weight, using the row counts directly rather than a composition decoder. -/
def refinedDegreeWeight (total targets : Nat) (oldShot eligible : Bool)
    (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) : Nat :=
  let cells := layerRefinedProductionDegreeCellListing targets oldShot eligible
  numericSequentialMultinomial total (cells.elements.map (fun cell => (row.val cell).val)) *
    (cells.elements.map (fun cell => layerRefinedProductionDegreeCellWeight cell ^ (row.val cell).val)).prod

/-- Every old class contributes its complete bounded composition population.
The functional fold retains the joint class list and return-shot increment. -/
def refinedClassMass (targets : Nat) (eligible : Bool) (classes : LayerRefinedProductionClasses)
    (observe : LayerRefinedProductionClassKey → Int) : Int :=
  classes.foldr (fun entry prior observe =>
    letI := refined_degree_rows_finite entry.snd targets entry.fst.snd eligible
    populationSum (fun row : LayerRefinedProductionDegreeRow entry.snd targets entry.fst.snd eligible =>
      (refinedDegreeWeight entry.snd targets entry.fst.snd eligible row : Int) * prior
        (fun tail => observe (layerRefinedProductionJoinClassKeys
          (layerRefinedProductionDegreeRowClasses entry.fst.fst entry.snd targets entry.fst.snd eligible row,
            layerRefinedProductionDegreeRowShots entry.snd targets entry.fst.snd eligible row) tail))))
    (fun observe => observe ([],0)) observe

theorem refined_degree_weight_native (total targets : Nat) (oldShot eligible : Bool)
    (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) :
    refinedDegreeWeight total targets oldShot eligible row=
      layerRefinedProductionDegreeRowWeight total targets oldShot eligible row := rfl

theorem refined_class_mass_raw_native (targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) (observe : LayerRefinedProductionClassKey → Int) :
    refinedClassMass targets eligible classes observe=
      weightedTableObservation (layerRefinedProductionClassesRawTable targets eligible classes) observe := by
  induction classes generalizing observe with
  | nil => simp [refinedClassMass,layerRefinedProductionClassesRawTable,weightedTableObservation]
  | cons head tail ih =>
    letI := refined_degree_rows_finite head.snd targets head.fst.snd eligible
    change populationSum _=_
    rw [listing_sum (layerRefinedProductionDegreeRows head.snd targets head.fst.snd eligible),
      layerRefinedProductionClassesRawTable,weighted_table_bind_observation,
      layer_refined_production_degree_class_table_observation]
    apply congrArg List.sum
    apply List.map_congr_left
    intro row _
    rw [refined_degree_weight_native]
    apply congrArg (fun term => (layerRefinedProductionDegreeRowWeight head.snd targets head.fst.snd eligible row : Int)*term)
    rw [weighted_table_pushforward_observation]
    exact ih _

theorem refined_class_mass_native (targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) (observe : LayerRefinedProductionClassKey → Int) :
    refinedClassMass targets eligible classes observe=
      weightedTableObservation (layerRefinedProductionClassesTable targets eligible classes) observe :=
  (refined_class_mass_raw_native targets eligible classes observe).trans
    (layer_refined_production_classes_table_observation targets eligible classes observe).symm

/-- Independent physical escape choices, grouped only by how many members
of each old class take their exit. Zero-degree classes are forced. -/
def refinedEscapeMass (classes : LayerRefinedProductionClasses)
    (observe : LayerRefinedProductionClasses → Int) : Int :=
  classes.foldr (fun entry prior observe =>
    if entry.fst.fst=0 then prior (fun tail => observe (layerRefinedProductionEscapeForced entry.snd entry.fst.snd ++ tail))
    else populationSum (fun picked : Fin (entry.snd+1) =>
      (Binomial entry.snd picked.val : Int) * prior (fun tail =>
        observe (layerRefinedProductionEscapeSplit entry.fst.fst entry.snd entry.fst.snd picked.val ++ tail))))
    (fun observe => observe []) observe

theorem refined_escape_mass_native (classes : LayerRefinedProductionClasses)
    (observe : LayerRefinedProductionClasses → Int) : refinedEscapeMass classes observe=
    weightedTableObservation (layerRefinedProductionEscapeRawTable classes) (fun key => observe key.fst) := by
  induction classes generalizing observe with
  | nil => simp [refinedEscapeMass,layerRefinedProductionEscapeRawTable,weightedTableObservation]
  | cons head tail ih =>
    change (if head.fst.fst=0 then _ else _)=_
    rw [layerRefinedProductionEscapeRawTable,weighted_table_bind_observation]
    by_cases zero : head.fst.fst=0
    · rw [ite_eq_left zero,layerRefinedProductionEscapeClassTable,ite_eq_left zero]
      simp only [weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.one_mul,Int.add_zero]
      change refinedEscapeMass tail (fun rest => observe (layerRefinedProductionEscapeForced head.snd head.fst.snd ++ rest))=
        weightedTableObservation (weightedTablePushforward
          (layerRefinedProductionJoinClassKeys (layerRefinedProductionEscapeForced head.snd head.fst.snd,0))
          (layerRefinedProductionEscapeRawTable tail)) (fun key => observe key.fst)
      rw [weighted_table_pushforward_observation]
      exact ih _
    · rw [ite_eq_right zero,layerRefinedProductionEscapeClassTable,ite_eq_right zero,
        listing_sum (finListing (head.snd+1))]
      unfold weightedTableObservation
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro picked _
      apply congrArg (fun term => (Binomial head.snd picked.val : Int)*term)
      change refinedEscapeMass tail (fun rest =>
          observe (layerRefinedProductionEscapeSplit head.fst.fst head.snd head.fst.snd picked.val ++ rest))=
        weightedTableObservation (weightedTablePushforward
          (layerRefinedProductionJoinClassKeys
            (layerRefinedProductionEscapeSplit head.fst.fst head.snd head.fst.snd picked.val,0))
          (layerRefinedProductionEscapeRawTable tail)) (fun key => observe key.fst)
      rw [weighted_table_pushforward_observation]
      exact ih _

end ReducibleFlow.Statement
