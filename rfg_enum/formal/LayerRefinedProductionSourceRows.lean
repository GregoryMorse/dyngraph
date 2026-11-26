module
public import LayerRefinedProductionPrefixNormalization
public import DependentPiLabelTransport
public import FinitePiBoundary

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {S : Type w} {T : Type z}

open Classical

abbrev LayerRefinedProductionSourceRows (V : Type u) (tag : S → Nat × Bool) (eligible : Bool) :=
  ∀ source, LayerOutgoingRow V (layerRefinedProductionReturnEligible (tag source).snd eligible)

noncomputable def layerRefinedProductionSourceRowsListing (sources : FiniteListing S)
    (targets : FiniteListing V) (tag : S → Nat × Bool) (eligible : Bool) :
    FiniteListing (LayerRefinedProductionSourceRows V tag eligible) :=
  generalPiListing sources (fun source =>
    layerOutgoingRowListing targets (layerRefinedProductionReturnEligible (tag source).snd eligible))

noncomputable def layerRefinedProductionSourceRowsObservation (sources : FiniteListing S)
    (targets : FiniteListing V) (tag : S → Nat × Bool) (eligible : Bool)
    (rows : LayerRefinedProductionSourceRows V tag eligible) : LayerRefinedPopulationObservation :=
  ((fun output => selectionSize sources.elements (fun source =>
    layerRefinedLiteralRowClass targets (tag source).fst (tag source).snd eligible (rows source) = output)),
    (sources.elements.map (fun source => bitValue (rows source).val.snd)).sum)

def layerRefinedProductionSourceRowCast (first second : Nat × Bool) (eligible : Bool)
    (same : first = second)
    (row : LayerOutgoingRow V (layerRefinedProductionReturnEligible first.snd eligible)) :
    LayerOutgoingRow V (layerRefinedProductionReturnEligible second.snd eligible) :=
  ⟨row.val, fun chosen => by rw [← same]; exact row.property chosen⟩

def layerRefinedProductionSourceRowsMap (labels : LabelIso S T)
    (first : S → Nat × Bool) (second : T → Nat × Bool)
    (same : ∀ source, second (labels.forward source) = first source) (eligible : Bool)
    (rows : LayerRefinedProductionSourceRows V first eligible) :
    LayerRefinedProductionSourceRows V second eligible :=
  fun target => layerRefinedProductionSourceRowCast _ _ eligible
    ((same (labels.backward target)).symm.trans (congrArg second (labels.right_inverse target)))
    (rows (labels.backward target))

def layerRefinedProductionSourceRowsLabels (labels : LabelIso S T)
    (first : S → Nat × Bool) (second : T → Nat × Bool)
    (same : ∀ source, second (labels.forward source) = first source) (eligible : Bool) :
    LabelIso (LayerRefinedProductionSourceRows V first eligible)
      (LayerRefinedProductionSourceRows V second eligible) where
  forward := layerRefinedProductionSourceRowsMap labels first second same eligible
  backward := layerRefinedProductionSourceRowsMap labels.symm second first
    (fun target => (same (labels.backward target)).symm.trans
      (congrArg second (labels.right_inverse target))) eligible
  left_inverse := by
    intro rows
    funext source
    apply Subtype.ext
    change (rows (labels.backward (labels.forward source))).val = (rows source).val
    rw [labels.left_inverse]
  right_inverse := by
    intro rows
    funext target
    apply Subtype.ext
    change (rows (labels.forward (labels.backward target))).val = (rows target).val
    rw [labels.right_inverse]

theorem layer_refined_production_source_rows_value (labels : LabelIso S T)
    (first : S → Nat × Bool) (second : T → Nat × Bool)
    (same : ∀ source, second (labels.forward source) = first source) (eligible : Bool)
    (rows : LayerRefinedProductionSourceRows V first eligible) (source : S) :
    ((layerRefinedProductionSourceRowsLabels labels first second same eligible).forward rows
      (labels.forward source)).val = (rows source).val := by
  change (rows (labels.backward (labels.forward source))).val = (rows source).val
  rw [labels.left_inverse]

theorem layer_refined_production_source_rows_class (targets : FiniteListing V)
    (labels : LabelIso S T) (first : S → Nat × Bool) (second : T → Nat × Bool)
    (same : ∀ source, second (labels.forward source) = first source) (eligible : Bool)
    (rows : LayerRefinedProductionSourceRows V first eligible) (source : S) :
    layerRefinedLiteralRowClass targets (second (labels.forward source)).fst
      (second (labels.forward source)).snd eligible
      ((layerRefinedProductionSourceRowsLabels labels first second same eligible).forward rows
        (labels.forward source)) =
      layerRefinedLiteralRowClass targets (first source).fst (first source).snd eligible (rows source) := by
  unfold layerRefinedLiteralRowClass
  rw [layer_refined_production_source_rows_value, same source]

/-- Whole updated histograms and added return shots are invariant under
the constructed old-tag-preserving source relabeling. -/
theorem layer_refined_production_source_rows_observation (sources : FiniteListing S)
    (targetSources : FiniteListing T) (targets : FiniteListing V) (labels : LabelIso S T)
    (first : S → Nat × Bool) (second : T → Nat × Bool)
    (same : ∀ source, second (labels.forward source) = first source) (eligible : Bool)
    (rows : LayerRefinedProductionSourceRows V first eligible) :
    layerRefinedProductionSourceRowsObservation sources targets first eligible rows =
      layerRefinedProductionSourceRowsObservation targetSources targets second eligible
        ((layerRefinedProductionSourceRowsLabels labels first second same eligible).forward rows) := by
  apply Prod.ext
  · funext output
    exact selection_size_marked_relabel sources targetSources labels _ _
      (fun source => Iff.of_eq (congrArg (fun key => key = output)
        (layer_refined_production_source_rows_class targets labels first second same eligible rows source)))
  · exact weighted_sum_relabel sources targetSources labels _ _
      (fun source => (congrArg (fun choice => bitValue choice.snd)
        (layer_refined_production_source_rows_value labels first second same eligible rows source)).symm)

theorem layer_refined_production_source_rows_weighted_transport (sources : FiniteListing S)
    (targetSources : FiniteListing T) (targets : FiniteListing V) (labels : LabelIso S T)
    (first : S → Nat × Bool) (second : T → Nat × Bool)
    (same : ∀ source, second (labels.forward source) = first source) (eligible : Bool)
    (observe : LayerRefinedPopulationObservation → Int) :
    ((layerRefinedProductionSourceRowsListing sources targets first eligible).elements.map
      (fun rows => observe (layerRefinedProductionSourceRowsObservation sources targets first eligible rows))).sum =
    ((layerRefinedProductionSourceRowsListing targetSources targets second eligible).elements.map
      (fun rows => observe (layerRefinedProductionSourceRowsObservation targetSources targets second eligible rows))).sum :=
  weighted_sum_relabel_integer _ _
    (layerRefinedProductionSourceRowsLabels labels first second same eligible) _ _
    (fun rows => congrArg observe
      (layer_refined_production_source_rows_observation sources targetSources targets labels first second same eligible rows))

end ReducibleFlow.Formal


