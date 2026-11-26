module
public import LayerRefinedProductionRawFocusQuery
public import LayerProductionRawSourcePlainQuery

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerProductionRawSourceFullRefinedQuery {cones frees : Nat} (input : LayerProductionRawSourceInput cones frees)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  layerRefinedProductionFixedFocusFullQuery (finListing cones) (layerProductionRawSourceFocus input)
    (layerProductionRawSourceAllowed input) (frees - bitValue input.returnLabel.isSome) input.returnLabel.isSome key histogram

def layerProductionRawSourcePhysicalRefinedQuery {cones frees : Nat} (input : LayerProductionRawSourceInput cones frees)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  layerRefinedProductionFixedFocusPhysicalQuery (finListing cones) (layerProductionRawSourceFocus input)
    (layerProductionRawSourceAllowed input) (frees - bitValue input.returnLabel.isSome) input.returnLabel.isSome key histogram

/-- All raw source inputs, including cyclic maps, have the complete
literal full degree/return histogram table at every original key. -/
theorem layer_production_raw_source_full_refined_query {cones frees : Nat} (input : LayerProductionRawSourceInput cones frees)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerProductionRawSourceFullRefinedQuery input key histogram =
      rawFocusAssemblyFullRefinedTable (finListing cones) (finListing frees) (layerProductionRawSourceFocus input)
        (fun vertex => layerProductionRawSourceAllowed input vertex = true) input.returnLabel key
        (layerRefinedProductionClassHistogram histogram) := by
  have exactTable := layer_refined_production_raw_fixed_focus_full_query (finListing cones) (finListing frees)
    (layerProductionRawSourceFocus input) (layerProductionRawSourceAllowed input) input.returnLabel key histogram
  rw [fin_listing_length] at exactTable
  exact exactTable

theorem layer_production_raw_source_physical_refined_query {cones frees : Nat} (input : LayerProductionRawSourceInput cones frees)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerProductionRawSourcePhysicalRefinedQuery input key histogram =
      rawFocusAssemblyPhysicalRefinedTable (finListing cones) (finListing frees) (layerProductionRawSourceFocus input)
        (fun vertex => layerProductionRawSourceAllowed input vertex = true) input.returnLabel key
        (layerRefinedProductionClassHistogram histogram) := by
  have exactTable := layer_refined_production_raw_fixed_focus_physical_query (finListing cones) (finListing frees)
    (layerProductionRawSourceFocus input) (layerProductionRawSourceAllowed input) input.returnLabel key histogram
  rw [fin_listing_length] at exactTable
  exact exactTable

theorem layer_production_raw_source_full_refined_functions (cones frees : Nat) (focus : Fin cones → Option (Fin cones))
    (allowed : Fin cones → Bool) (ret : Option (Fin frees)) (key : Nat × Nat × Bool)
    (histogram : LayerRefinedProductionClasses) :
    layerProductionRawSourceFullRefinedQuery (layerProductionRawSourceOfFunctions cones frees focus allowed ret) key histogram =
      rawFocusAssemblyFullRefinedTable (finListing cones) (finListing frees) focus (fun vertex => allowed vertex = true) ret key
        (layerRefinedProductionClassHistogram histogram) := by
  rw [layer_production_raw_source_full_refined_query, layer_production_raw_source_functions_focus,
    layer_production_raw_source_functions_allowed]
  rfl

theorem layer_production_raw_source_physical_refined_functions (cones frees : Nat) (focus : Fin cones → Option (Fin cones))
    (allowed : Fin cones → Bool) (ret : Option (Fin frees)) (key : Nat × Nat × Bool)
    (histogram : LayerRefinedProductionClasses) :
    layerProductionRawSourcePhysicalRefinedQuery (layerProductionRawSourceOfFunctions cones frees focus allowed ret) key histogram =
      rawFocusAssemblyPhysicalRefinedTable (finListing cones) (finListing frees) focus (fun vertex => allowed vertex = true) ret key
        (layerRefinedProductionClassHistogram histogram) := by
  rw [layer_production_raw_source_physical_refined_query, layer_production_raw_source_functions_focus,
    layer_production_raw_source_functions_allowed]
  rfl

theorem layer_production_raw_source_checked_full_refined_query {cones frees : Nat}
    (input : LayerProductionSourceInput cones frees) (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerProductionRawSourceFullRefinedQuery (layerProductionRawSourceOfCheckedInput input) key histogram =
      layerProductionSourceFullRefinedQuery input key histogram := rfl

theorem layer_production_raw_source_checked_physical_refined_query {cones frees : Nat}
    (input : LayerProductionSourceInput cones frees) (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerProductionRawSourcePhysicalRefinedQuery (layerProductionRawSourceOfCheckedInput input) key histogram =
      layerProductionSourcePhysicalRefinedQuery input key histogram := rfl

end ReducibleFlow.Formal

