module
public import LayerProductionSourceWords

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerProductionSourcePlainCache {cones frees : Nat} (input : LayerProductionSourceInput cones frees) :
    LayerPlainProductionCacheData (Fin cones) :=
  layerPlainProductionRootCache (Fin cones) (layerProductionSourcePhysical input) input.returnLabel.isSome

def layerProductionSourceRefinedCache {cones frees : Nat} (input : LayerProductionSourceInput cones frees) :
    LayerRefinedProductionCacheData (Fin cones) :=
  layerRefinedProductionRootCache (Fin cones) (layerProductionSourcePhysical input) input.returnLabel.isSome

theorem layer_production_source_plain_root_key {cones frees : Nat} (input : LayerProductionSourceInput cones frees) :
    layerPlainProductionEncodeCache (finListing cones) (layerProductionSourcePlainCache input) =
      ⟨List.replicate cones false, List.replicate cones false, 0, 0, 0,
        frees - bitValue input.returnLabel.isSome, if input.returnLabel.isSome then 1 else 0⟩ := by
  simp only [layerPlainProductionEncodeCache, layerProductionSourcePlainCache, layerPlainProductionRootCache,
    layerProductionSourcePhysical, finListing, List.map_const', List.length_finRange]

theorem layer_production_source_refined_root_key {cones frees : Nat} (input : LayerProductionSourceInput cones frees) :
    layerRefinedProductionEncodeCache (finListing cones) (layerProductionSourceRefinedCache input) =
      ⟨List.replicate cones false, List.replicate cones false, 0, [],
        frees - bitValue input.returnLabel.isSome, if input.returnLabel.isSome then 1 else 0⟩ := by
  simp only [layerRefinedProductionEncodeCache, layerProductionSourceRefinedCache, layerRefinedProductionRootCache,
    layerProductionSourcePhysical, finListing, List.map_const', List.length_finRange]

theorem layer_production_source_root_mode_projection {cones frees : Nat} (input : LayerProductionSourceInput cones frees) :
    layerRefinedProductionCachePlain (layerProductionSourceRefinedCache input) = layerProductionSourcePlainCache input := rfl

/-- The source's numeric free population is exactly the actual physical
free subtype, with the optional virtual return excluded once. -/
theorem layer_production_source_physical_count {cones frees : Nat} (input : LayerProductionSourceInput cones frees) :
    (layerRefinedProductionPhysicalSourceListing (finListing frees) input.returnLabel).elements.length =
      layerProductionSourcePhysical input := by
  rw [layer_refined_production_physical_source_count, fin_listing_length]
  rfl

/-- The six-field refined source state represents the full actual empty
prefix, rather than merely satisfying numerical self-consistency checks. -/
theorem layer_production_source_root_prefix_rep {cones frees : Nat} (input : LayerProductionSourceInput cones frees) :
    LayerRefinedProductionPrefixRep (finListing frees)
      (layerEmptyPrefixPlan (layerProductionSourceForest input) input.returnLabel)
      (layerZeroTrackedValues (Fin frees)) (layerProductionSourceRefinedCache input) := by
  have represented := layer_refined_production_root_prefix_rep (finListing frees)
    (layerEmptyPrefixPlan (layerProductionSourceForest input) input.returnLabel) rfl
  change LayerRefinedProductionPrefixRep (finListing frees)
    (layerEmptyPrefixPlan (layerProductionSourceForest input) input.returnLabel) (layerZeroTrackedValues (Fin frees))
    (layerRefinedProductionRootCache (Fin cones)
      (layerRefinedProductionPhysicalSourceListing (finListing frees) input.returnLabel).elements.length
      input.returnLabel.isSome) at represented
  rw [layer_production_source_physical_count] at represented
  exact represented

theorem layer_production_source_root_remaining {cones frees : Nat} (input : LayerProductionSourceInput cones frees) :
    layerRefinedProductionCacheRemaining (finListing cones) (layerProductionSourceRefinedCache input) = cones + frees := by
  have returnBound := layer_production_source_return_population input
  unfold layerRefinedProductionCacheRemaining layerProductionSourceRefinedCache layerRefinedProductionCachePlain
    layerRefinedProductionRootCache layerPlainProductionCacheRemaining layerProductionSourcePhysical
  simp only [Bool.false_or, Bool.not_false, finListing]
  rw [show (List.finRange cones).filter (fun _ => true) = List.finRange cones from
    List.filter_eq_self.mpr (fun _ _ => rfl), List.length_finRange]
  cases selected : input.returnLabel.isSome <;> simp [selected, bitValue] at returnBound ⊢ <;> omega

end ReducibleFlow.Formal

