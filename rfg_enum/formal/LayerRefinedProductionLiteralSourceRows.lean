module
public import LayerRefinedProductionSourceRows

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def layerRefinedProductionRowsToLiteral (eligible : Bool) :
    (classes : LayerRefinedProductionClasses) →
      LayerRefinedProductionSourceRows V (layerRefinedProductionClassSourceTag classes) eligible →
      LayerRefinedLiteralClassAssignments V eligible classes
  | [], _ => PUnit.unit
  | _ :: tail, rows => (fun source => rows (.inl source),
      layerRefinedProductionRowsToLiteral eligible tail (fun source => rows (.inr source)))

def layerRefinedProductionLiteralToRows (eligible : Bool) :
    (classes : LayerRefinedProductionClasses) →
      LayerRefinedLiteralClassAssignments V eligible classes →
      LayerRefinedProductionSourceRows V (layerRefinedProductionClassSourceTag classes) eligible
  | [], _ => fun source => nomatch source
  | _ :: tail, rows => fun source => match source with
    | .inl source => rows.fst source
    | .inr source => layerRefinedProductionLiteralToRows eligible tail rows.snd source

theorem layer_refined_production_literal_to_rows_inverse (eligible : Bool)
    (classes : LayerRefinedProductionClasses)
    (rows : LayerRefinedProductionSourceRows V (layerRefinedProductionClassSourceTag classes) eligible) :
    layerRefinedProductionLiteralToRows eligible classes
      (layerRefinedProductionRowsToLiteral eligible classes rows) = rows := by
  induction classes with
  | nil => funext source; exact nomatch source
  | cons head tail ih =>
    funext source
    cases source with
    | inl source => rfl
    | inr source => exact congrFun (ih (fun item => rows (.inr item))) source

theorem layer_refined_production_rows_to_literal_inverse (eligible : Bool)
    (classes : LayerRefinedProductionClasses)
    (rows : LayerRefinedLiteralClassAssignments V eligible classes) :
    layerRefinedProductionRowsToLiteral eligible classes
      (layerRefinedProductionLiteralToRows eligible classes rows) = rows := by
  induction classes with
  | nil => cases rows; rfl
  | cons head tail ih =>
    apply Prod.ext
    · rfl
    · exact ih rows.snd

def layerRefinedProductionLiteralSourceRowsLabels (eligible : Bool)
    (classes : LayerRefinedProductionClasses) :
    LabelIso (LayerRefinedProductionSourceRows V (layerRefinedProductionClassSourceTag classes) eligible)
      (LayerRefinedLiteralClassAssignments V eligible classes) where
  forward := layerRefinedProductionRowsToLiteral eligible classes
  backward := layerRefinedProductionLiteralToRows eligible classes
  left_inverse := layer_refined_production_literal_to_rows_inverse eligible classes
  right_inverse := layer_refined_production_rows_to_literal_inverse eligible classes

theorem layer_refined_production_cons_source_rows_observation (targets : FiniteListing V)
    (eligible : Bool) (head : (Nat × Bool) × Nat) (tail : LayerRefinedProductionClasses)
    (rows : LayerRefinedProductionSourceRows V
      (layerRefinedProductionClassSourceTag (head :: tail)) eligible) :
    layerRefinedProductionSourceRowsObservation
      (layerRefinedProductionClassSourceListing (head :: tail)) targets
      (layerRefinedProductionClassSourceTag (head :: tail)) eligible rows =
    layerRefinedPopulationObservationAdd
      (layerRefinedLiteralAssignmentObservation (finListing head.snd) targets
        head.fst.fst head.fst.snd eligible (fun source => rows (.inl source)))
      (layerRefinedProductionSourceRowsObservation
        (layerRefinedProductionClassSourceListing tail) targets
        (layerRefinedProductionClassSourceTag tail) eligible (fun source => rows (.inr source))) := by
  apply Prod.ext
  · funext output
    have masks : (fun source : LayerRefinedProductionClassSource (head :: tail) =>
        layerRefinedLiteralRowClass targets
          (layerRefinedProductionClassSourceTag (head :: tail) source).fst
          (layerRefinedProductionClassSourceTag (head :: tail) source).snd eligible (rows source) = output) =
        Sum.elim
          (fun source => layerRefinedLiteralRowClass targets head.fst.fst head.fst.snd eligible
            (rows (.inl source)) = output)
          (fun source => layerRefinedLiteralRowClass targets
            (layerRefinedProductionClassSourceTag tail source).fst
            (layerRefinedProductionClassSourceTag tail source).snd eligible (rows (.inr source)) = output) := by
      funext source
      cases source <;> rfl
    change selectionSize (sumListing (finListing head.snd)
      (layerRefinedProductionClassSourceListing tail)).elements _ = _
    rw [masks]
    exact selection_size_marked_sum _ _ _ _
  · change ((sumListing (finListing head.snd) (layerRefinedProductionClassSourceListing tail)).elements.map
      (fun source => bitValue (rows source).val.snd)).sum = _
    simp only [sumListing, List.map_append, List.map_map, Function.comp_def, List.sum_append]
    rfl

theorem layer_refined_production_literal_source_rows_observation (targets : FiniteListing V)
    (eligible : Bool) (classes : LayerRefinedProductionClasses)
    (rows : LayerRefinedProductionSourceRows V (layerRefinedProductionClassSourceTag classes) eligible) :
    layerRefinedProductionSourceRowsObservation (layerRefinedProductionClassSourceListing classes)
      targets (layerRefinedProductionClassSourceTag classes) eligible rows =
    layerRefinedLiteralClassObservation targets eligible classes
      (layerRefinedProductionRowsToLiteral eligible classes rows) := by
  induction classes with
  | nil => apply Prod.ext <;> rfl
  | cons head tail ih =>
    rw [layer_refined_production_cons_source_rows_observation]
    change layerRefinedPopulationObservationAdd
      (layerRefinedLiteralAssignmentObservation (finListing head.snd) targets head.fst.fst head.fst.snd
        eligible (fun source => rows (.inl source)))
      (layerRefinedProductionSourceRowsObservation (layerRefinedProductionClassSourceListing tail)
        targets (layerRefinedProductionClassSourceTag tail) eligible (fun source => rows (.inr source))) = _
    rw [ih (fun source => rows (.inr source))]
    rfl

theorem layer_refined_production_class_source_rows_literal_sum (targets : FiniteListing V)
    (eligible : Bool) (classes : LayerRefinedProductionClasses)
    (observe : LayerRefinedPopulationObservation → Int) :
    ((layerRefinedProductionSourceRowsListing (layerRefinedProductionClassSourceListing classes)
      targets (layerRefinedProductionClassSourceTag classes) eligible).elements.map
        (fun rows => observe (layerRefinedProductionSourceRowsObservation
          (layerRefinedProductionClassSourceListing classes) targets
          (layerRefinedProductionClassSourceTag classes) eligible rows))).sum =
    ((layerRefinedLiteralClassAssignmentsListing targets eligible classes).elements.map
      (fun rows => observe (layerRefinedLiteralClassObservation targets eligible classes rows))).sum :=
  weighted_sum_relabel_integer _ _ (layerRefinedProductionLiteralSourceRowsLabels eligible classes) _ _
    (fun rows => congrArg observe
      (layer_refined_production_literal_source_rows_observation targets eligible classes rows))

end ReducibleFlow.Formal

