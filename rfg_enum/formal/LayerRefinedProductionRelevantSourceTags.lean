module
public import LayerRefinedProductionRawChildState
public import LayerRelevantTrackedFutures

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

abbrev LayerRefinedProductionRelevantTag := (LayerPlacementCohort × Bool) × (Nat × Bool)

/-- Full physical tags are retained. Only the historical previous/older
cohort of an already-placed virtual return is forgotten. -/
noncomputable def layerRefinedProductionRelevantSourceTag (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (source : F) : LayerRefinedProductionRelevantTag :=
  ((layerPlainRelevantTag (layerFreeCohortTag plan source, false)).fst,
    layerRefinedProductionTrackedSourceTag value source)

theorem layer_refined_production_relevant_source_marker (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (source : F) :
    (layerRefinedProductionRelevantSourceTag plan value source).fst.snd = decide (plan.ret = some source) :=
  layer_plain_relevant_tag_marker (layerFreeCohortTag plan source, false)

theorem layer_refined_production_relevant_source_value (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (source : F) :
    (layerRefinedProductionRelevantSourceTag plan value source).snd =
      layerRefinedProductionTrackedSourceTag value source := rfl

theorem layer_refined_production_relevant_source_unplaced (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (source : F) :
    (layerRefinedProductionRelevantSourceTag plan value source).fst.fst = .unplaced ↔
      plan.position (.inr source) = 0 :=
  (layer_plain_relevant_tag_unplaced (layerFreeCohortTag plan source, false)).trans
    (layer_placement_cohort_unplaced plan (.inr source))

theorem layer_refined_production_relevant_physical_tag (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (cohort : LayerPlacementCohort) (output : Nat × Bool) (source : F) :
    layerRefinedProductionRelevantSourceTag plan value source = ((cohort, false), output) ↔
      LayerRefinedProductionCohortSource plan cohort source ∧
        layerRefinedProductionTrackedSourceTag value source = output := by
  constructor
  · intro same
    have marker := congrArg (fun tag : LayerRefinedProductionRelevantTag => tag.fst.snd) same
    rw [layer_refined_production_relevant_source_marker] at marker
    have physical := of_decide_eq_false marker
    have raw := same
    have markerZero : (layerFreeCohortTag plan source).snd = false := decide_eq_false physical
    simp only [layerRefinedProductionRelevantSourceTag,
      layer_plain_relevant_tag_physical (layerFreeCohortTag plan source, false) markerZero] at raw
    exact ⟨⟨physical, congrArg (fun tag : LayerRefinedProductionRelevantTag => tag.fst.fst) raw⟩,
      congrArg Prod.snd raw⟩
  · rintro ⟨⟨physical, placement⟩, outputMatch⟩
    simp [layerRefinedProductionRelevantSourceTag, layerFreeCohortTag,
      layerPlainRelevantTag, physical, placement, outputMatch]

theorem layer_refined_production_relevant_virtual_tag (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (cohort : LayerPlacementCohort) (output : Nat × Bool) (source : F) :
    layerRefinedProductionRelevantSourceTag plan value source = ((cohort, true), output) ↔
      plan.ret = some source ∧
        (if plan.position (.inr source) = 0 then LayerPlacementCohort.unplaced else .older) = cohort ∧
          output = (0, false) := by
  by_cases named : plan.ret = some source
  · have zero := idle source (Or.inr named)
    have collapsed :
        (if layerPlacementCohort plan (.inr source) = .unplaced then LayerPlacementCohort.unplaced else .older) =
        (if plan.position (.inr source) = 0 then LayerPlacementCohort.unplaced else .older) := by
      by_cases unplaced : plan.position (.inr source) = 0
      · have cohortZero := (layer_placement_cohort_unplaced plan (.inr source)).mpr unplaced
        simp [cohortZero, unplaced]
      · have notZero : layerPlacementCohort plan (.inr source) ≠ .unplaced :=
          fun same => unplaced ((layer_placement_cohort_unplaced plan (.inr source)).mp same)
        simp [notZero, unplaced]
    simp [layerRefinedProductionRelevantSourceTag, layerFreeCohortTag, layerPlainRelevantTag,
      layerRefinedProductionTrackedSourceTag, named, zero.1, zero.2, collapsed] <;> simp [eq_comm]
  · have impossible : layerRefinedProductionRelevantSourceTag plan value source ≠ ((cohort, true), output) := by
      intro same
      have marker := congrArg (fun tag : LayerRefinedProductionRelevantTag => tag.fst.snd) same
      rw [layer_refined_production_relevant_source_marker] at marker
      exact named (of_decide_eq_true marker)
    simp [named, impossible]

theorem layer_refined_production_relevant_physical_population (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cohort : LayerPlacementCohort) (output : Nat × Bool) :
    (tagFiberListing frees (layerRefinedProductionRelevantSourceTag plan value) ((cohort, false), output)).elements.length =
      selectionSize (layerRefinedProductionCohortSourceListing frees plan cohort).elements
        (fun source => layerRefinedProductionTrackedSourceTag value source.val = output) := by
  change (subtypeListing frees (fun source =>
    layerRefinedProductionRelevantSourceTag plan value source = ((cohort, false), output))).elements.length = _
  rw [selection_size_listing, layerRefinedProductionCohortSourceListing,
    layer_refined_production_restricted_tag_count frees (LayerRefinedProductionCohortSource plan cohort)]
  apply congrArg (selectionSize frees.elements)
  funext source
  exact propext (layer_refined_production_relevant_physical_tag plan value cohort output source)

end ReducibleFlow.Formal

