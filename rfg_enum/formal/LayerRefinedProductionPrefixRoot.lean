module
public import LayerRefinedProductionPrefixRepresentation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_refined_production_root_position_zero (plan : LayerPrefixPlan C F)
    (root : plan.depth = 0) (node : Sum C F) : plan.position node = 0 := by
  have bound := plan.bounded node
  omega

theorem layer_refined_production_root_cohort (plan : LayerPrefixPlan C F)
    (root : plan.depth = 0) (node : Sum C F) :
    layerPlacementCohort plan node = .unplaced :=
  (layer_placement_cohort_unplaced plan node).mpr
    (layer_refined_production_root_position_zero plan root node)

theorem layer_refined_production_root_cohort_count (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (root : plan.depth = 0) (cohort : LayerPlacementCohort)
    (notUnplaced : cohort ≠ .unplaced) :
    (layerRefinedProductionCohortSourceListing frees plan cohort).elements.length = 0 := by
  rw [layerRefinedProductionCohortSourceListing, selection_size_listing]
  apply (selection_size_zero_iff_absent frees _).mpr
  intro source hit
  have same : .unplaced = cohort :=
    (layer_refined_production_root_cohort plan root (.inr source)).symm.trans hit.2
  exact notUnplaced same.symm

theorem layer_refined_production_root_unplaced_physical (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (root : plan.depth = 0) :
    (layerRefinedProductionCohortSourceListing frees plan .unplaced).elements.length =
      (layerRefinedProductionPhysicalSourceListing frees plan.ret).elements.length := by
  rw [layerRefinedProductionCohortSourceListing, layerRefinedProductionPhysicalSourceListing,
    selection_size_listing, selection_size_listing]
  have masks : LayerRefinedProductionCohortSource plan .unplaced =
      (fun source => plan.ret ≠ some source) := by
    funext source
    apply propext
    exact ⟨fun hit => hit.1, fun hit => ⟨hit,
      layer_refined_production_root_cohort plan root (.inr source)⟩⟩
  rw [masks]

theorem layer_refined_production_root_return_status (plan : LayerPrefixPlan C F)
    (root : plan.depth = 0) :
    layerRefinedProductionLiteralReturnStatus plan = if plan.ret.isSome then 1 else 0 := by
  cases ret : plan.ret with
  | none => simp [layerRefinedProductionLiteralReturnStatus, ret]
  | some source =>
    simp [layerRefinedProductionLiteralReturnStatus, ret,
      layer_refined_production_root_position_zero plan root (.inr source)]

theorem layer_refined_production_zero_previous (plan : LayerPrefixPlan C F) :
    LayerRefinedProductionPreviousZero plan (layerZeroTrackedValues F) :=
  fun _ _ => ⟨rfl, rfl⟩

/-- The raw initial cache represents the literal zero prefix, with the
optional return removed from the physical population. -/
theorem layer_refined_production_root_prefix_rep (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (root : plan.depth = 0) :
    LayerRefinedProductionPrefixRep frees plan (layerZeroTrackedValues F)
      (layerRefinedProductionRootCache C
        (layerRefinedProductionPhysicalSourceListing frees plan.ret).elements.length plan.ret.isSome) := by
  constructor
  · intro cone
    simp [layerRefinedProductionRootCache, layer_refined_production_root_cohort plan root]
  · intro cone
    simp [layerRefinedProductionRootCache, layer_refined_production_root_cohort plan root]
  · exact (layer_refined_production_root_cohort_count frees plan root .previous (by decide)).symm
  · exact layer_refined_production_zero_previous plan
  · intro output
    have empty : (layerRefinedProductionCohortSourceListing frees plan .older).elements = [] :=
      List.length_eq_zero_iff.mp
        (layer_refined_production_root_cohort_count frees plan root .older (by decide))
    simp [empty, selectionSize, layerRefinedProductionRootCache, layerRefinedProductionClassHistogram]
  · exact (layer_refined_production_root_unplaced_physical frees plan root).symm
  · exact (layer_refined_production_root_return_status plan root).symm

end ReducibleFlow.Formal

