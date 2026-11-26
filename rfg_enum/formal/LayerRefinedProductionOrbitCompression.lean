module
public import LayerRefinedProductionFocusWeights

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- Exact complete orbit sum for the native masked memo query. The
quotient-image listing specifies the mathematical orbits; it does not
provide the still-required executable rooted-shape enumeration. -/
theorem layer_refined_production_complete_orbit_query [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (allowed up : C → Bool) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    ((forestListing cones).elements.map (fun forest =>
      layerRefinedProductionMaskedRootQuery cones forest.val allowed up
        (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram)).sum =
    ((finiteTagImageListing (forestListing cones) (@focusOrbitTag C)).elements.map (fun image =>
      (focusShapeLabelMultiplicity cones (finiteTagImageRepresentative (@focusOrbitTag C) image) : Int) *
        layerRefinedProductionMaskedRootQuery cones
          (finiteTagImageRepresentative (@focusOrbitTag C) image).val allowed up
          (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram)).sum := by
  let tag := @focusOrbitTag C
  let images := finiteTagImageListing (forestListing cones) tag
  let fibers := fun image => tagFiberListing (forestListing cones) (finiteTagImageTag tag) image
  let weight := fun forest : RootedFocusForest C =>
    layerRefinedProductionMaskedRootQuery cones forest.val allowed up
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram
  have reindexed := weighted_sum_relabel_integer (forestListing cones) (sigmaListing images fibers)
    (finiteTagImageFiberLabels tag) weight (fun focused => weight focused.snd.val) (fun _ => rfl)
  have grouped := weighted_sigma_sum_integer images fibers (fun focused => weight focused.snd.val)
  refine reindexed.trans (grouped.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro image _
  have each : ∀ forest : TagFiber (finiteTagImageTag tag) image,
      weight forest.val = weight (finiteTagImageRepresentative tag image) := by
    intro forest
    apply layer_refined_production_focus_orbit_query_constant cones frees forest.val
      (finiteTagImageRepresentative tag image) _ allowed up ret key histogram
    exact (congrArg Subtype.val forest.property).trans
      (finite_tag_image_representative_tag tag image).symm
  have uniform := congrArg List.sum (List.map_congr_left
    (l := (fibers image).elements) (fun forest _ => each forest))
  refine uniform.trans ((finite_listing_constant_integer _ _).trans ?_)
  rw [cardinality_from_listing _ (fibers image)]
  change weight (finiteTagImageRepresentative tag image) *
      ((tagFiberListing (forestListing cones) (finiteTagImageTag tag) image).elements.length : Int) = _
  rw [focus_orbit_image_fiber_count cones image]
  exact Int.mul_comm _ _

/-- Every orbit-weighted native query equals the independent complete
level assembly count at the exact key, physical histogram and labeled exit mask. -/
theorem layer_refined_production_orbit_query_assembly [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (allowed up : C → Bool) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    ((finiteTagImageListing (forestListing cones) (@focusOrbitTag C)).elements.map (fun image =>
      (focusShapeLabelMultiplicity cones (finiteTagImageRepresentative (@focusOrbitTag C) image) : Int) *
        layerRefinedProductionMaskedRootQuery cones
          (finiteTagImageRepresentative (@focusOrbitTag C) image).val allowed up
          (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram)).sum =
    levelAssemblyExitMaskedTable cones frees (fun c => allowed c = true) ret (fun c => up c = true)
      (levelPhysicalRefinedDataWeight cones frees ret key
        (layerRefinedProductionClassHistogram histogram)) :=
  (layer_refined_production_complete_orbit_query cones frees allowed up ret key histogram).symm.trans
    (layer_refined_production_masked_all_focus cones frees allowed up ret key histogram)

end ReducibleFlow.Formal

