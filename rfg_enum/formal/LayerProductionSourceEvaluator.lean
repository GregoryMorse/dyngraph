module
public import LayerProductionSourceRoot
public import LayerRefinedProductionGeneratedOrbitQuery

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerProductionSourcePlainQuery {cones frees : Nat} (input : LayerProductionSourceInput cones frees)
    (key : Nat × Nat × Bool) : Int :=
  layerPlainProductionFixedFocusQuery (finListing cones) (layerProductionSourceForest input).val
    (layerProductionSourceAllowed input) (layerProductionSourcePhysical input) input.returnLabel.isSome key

def layerProductionSourceFullRefinedQuery {cones frees : Nat} (input : LayerProductionSourceInput cones frees)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  layerRefinedProductionFixedFocusFullQuery (finListing cones) (layerProductionSourceForest input).val
    (layerProductionSourceAllowed input) (layerProductionSourcePhysical input) input.returnLabel.isSome key histogram

def layerProductionSourcePhysicalRefinedQuery {cones frees : Nat} (input : LayerProductionSourceInput cones frees)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  layerRefinedProductionFixedFocusPhysicalQuery (finListing cones) (layerProductionSourceForest input).val
    (layerProductionSourceAllowed input) (layerProductionSourcePhysical input) input.returnLabel.isSome key histogram

/-- Numeric (c,f,E,rho) plain source driver versus the full independent
fixed-focus table of Definition levelasm, without an extra portal premise. -/
theorem layer_production_source_plain_query {cones frees : Nat} (input : LayerProductionSourceInput cones frees)
    (key : Nat × Nat × Bool) :
    layerProductionSourcePlainQuery input key =
      fixedFocusAssemblyPlainTable (finListing cones) (finListing frees) (layerProductionSourceForest input)
        (fun vertex => layerProductionSourceAllowed input vertex = true) input.returnLabel key := by
  have exactTable := layer_plain_production_fixed_focus_query (finListing cones) (finListing frees)
    (layerProductionSourceForest input) (layerProductionSourceAllowed input) input.returnLabel key
  rw [fin_listing_length] at exactTable
  exact exactTable

theorem layer_production_source_full_refined_query {cones frees : Nat} (input : LayerProductionSourceInput cones frees)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerProductionSourceFullRefinedQuery input key histogram =
      fixedFocusAssemblyFullRefinedTable (finListing cones) (finListing frees) (layerProductionSourceForest input)
        (fun vertex => layerProductionSourceAllowed input vertex = true) input.returnLabel key
        (layerRefinedProductionClassHistogram histogram) := by
  have exactTable := layer_refined_production_fixed_focus_full_query (finListing cones) (finListing frees)
    (layerProductionSourceForest input) (layerProductionSourceAllowed input) input.returnLabel key histogram
  rw [fin_listing_length] at exactTable
  exact exactTable

theorem layer_production_source_physical_refined_query {cones frees : Nat} (input : LayerProductionSourceInput cones frees)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerProductionSourcePhysicalRefinedQuery input key histogram =
      fixedFocusAssemblyPhysicalRefinedTable (finListing cones) (finListing frees) (layerProductionSourceForest input)
        (fun vertex => layerProductionSourceAllowed input vertex = true) input.returnLabel key
        (layerRefinedProductionClassHistogram histogram) := by
  have exactTable := layer_refined_production_fixed_focus_physical_query (finListing cones) (finListing frees)
    (layerProductionSourceForest input) (layerProductionSourceAllowed input) input.returnLabel key histogram
  rw [fin_listing_length] at exactTable
  exact exactTable

/-- Direct source-word frontend for the complete optimized refined
all-focus evaluator, with the entire labeled exit word retained. -/
def layerProductionSourceOrbitQuery {cones frees : Nat} (input : LayerProductionSourceInput cones frees)
    (upWord : List Bool) (width : upWord.length = cones)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  layerRefinedProductionGeneratedOrbitQuery (finListing cones) (layerProductionSourceAllowed input)
    (layerProductionReadWord cones upWord width) (layerProductionSourcePhysical input) input.returnLabel.isSome key histogram

theorem layer_production_source_orbit_query {cones frees : Nat} (input : LayerProductionSourceInput cones frees)
    (upWord : List Bool) (width : upWord.length = cones)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerProductionSourceOrbitQuery input upWord width key histogram =
      levelAssemblyExitMaskedTable (finListing cones) (finListing frees)
        (fun vertex => layerProductionSourceAllowed input vertex = true) input.returnLabel
        (fun vertex => layerProductionReadWord cones upWord width vertex = true)
        (levelPhysicalRefinedDataWeight (finListing cones) (finListing frees) input.returnLabel key
          (layerRefinedProductionClassHistogram histogram)) := by
  have exactTable := layer_refined_production_generated_orbit_query_assembly (finListing cones) (finListing frees)
    (layerProductionSourceAllowed input) (layerProductionReadWord cones upWord width) input.returnLabel key histogram
  rw [fin_listing_length] at exactTable
  exact exactTable

/-- Serializing an arbitrary acyclic indexed focus function changes
neither its literal fixed-focus table nor the actual source query. -/
theorem layer_production_source_plain_functions (cones frees : Nat) (forest : RootedFocusForest (Fin cones))
    (allowed : Fin cones → Bool) (ret : Option (Fin frees)) (key : Nat × Nat × Bool) :
    layerProductionSourcePlainQuery (layerProductionSourceOfFunctions cones frees forest.val allowed ret forest.property) key =
      fixedFocusAssemblyPlainTable (finListing cones) (finListing frees) forest (fun vertex => allowed vertex = true) ret key := by
  rw [layer_production_source_plain_query, layer_production_source_functions_focus,
    layer_production_source_functions_allowed]
  rfl

theorem layer_production_source_physical_refined_functions (cones frees : Nat)
    (forest : RootedFocusForest (Fin cones)) (allowed : Fin cones → Bool) (ret : Option (Fin frees))
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerProductionSourcePhysicalRefinedQuery
      (layerProductionSourceOfFunctions cones frees forest.val allowed ret forest.property) key histogram =
      fixedFocusAssemblyPhysicalRefinedTable (finListing cones) (finListing frees) forest
        (fun vertex => allowed vertex = true) ret key (layerRefinedProductionClassHistogram histogram) := by
  rw [layer_production_source_physical_refined_query, layer_production_source_functions_focus,
    layer_production_source_functions_allowed]
  rfl

end ReducibleFlow.Formal

