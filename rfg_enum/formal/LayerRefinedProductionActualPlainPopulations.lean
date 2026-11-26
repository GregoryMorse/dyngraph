module
public import LayerRefinedProductionRawSourceEmission

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

theorem layer_refined_production_restricted_test_count (frees : FiniteListing F)
    (P test : F → Prop) :
    selectionSize (subtypeListing frees P).elements (fun source => test source.val) =
      selectionSize frees.elements (fun source => P source ∧ test source) := by
  have counted := contained_selection_size frees
    (S := P) (P := fun source => P source ∧ test source) (fun _ hit => hit.1)
  have masks : subsetRestriction P (fun source => P source ∧ test source) =
      (fun source : {source // P source} => test source.val) := by
    funext source
    apply propext
    exact ⟨fun hit => hit.2, fun hit => ⟨source.property, hit⟩⟩
  rw [masks] at counted
  exact counted

theorem layer_refined_production_plain_physical_tag (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (cohort : LayerPlacementCohort) (positive : Bool) (source : F) :
    layerFreeCohortValueTag plan (fun item => layerDegreePositiveBit (value.degree item)) source =
      ((cohort, false), positive) ↔
    LayerRefinedProductionCohortSource plan cohort source ∧ layerDegreePositiveBit (value.degree source) = positive := by
  constructor
  · intro same
    have placement := congrArg (fun tag : LayerPlainMergedSourceTag => tag.fst.fst) same
    have marker := congrArg (fun tag : LayerPlainMergedSourceTag => tag.fst.snd) same
    have degree := congrArg (fun tag : LayerPlainMergedSourceTag => tag.snd) same
    exact ⟨⟨of_decide_eq_false marker, placement⟩, degree⟩
  · rintro ⟨⟨physical, placement⟩, degree⟩
    exact Prod.ext (Prod.ext placement (decide_eq_false physical)) degree

/-- Every plain physical population is the corresponding literal
physical cohort counted by its degree-positivity bit. -/
theorem layer_refined_production_plain_physical_population (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cohort : LayerPlacementCohort) (positive : Bool) :
    layerPlainPhysicalPopulation (layerPlainCountStateOfPlan frees plan value) cohort positive =
      selectionSize (layerRefinedProductionCohortSourceListing frees plan cohort).elements
        (fun source => layerDegreePositiveBit (value.degree source.val) = positive) := by
  change (subtypeListing frees (fun source => layerFreeCohortValueTag plan
    (fun item => layerDegreePositiveBit (value.degree item)) source = ((cohort, false), positive))).elements.length = _
  rw [selection_size_listing, layerRefinedProductionCohortSourceListing]
  rw [layer_refined_production_restricted_test_count frees
    (LayerRefinedProductionCohortSource plan cohort)
    (fun source => layerDegreePositiveBit (value.degree source) = positive)]
  apply congrArg (selectionSize frees.elements)
  funext source
  exact propext (layer_refined_production_plain_physical_tag plan value cohort positive source)

theorem layer_refined_production_degree_bit_native (degree : Nat) :
    layerDegreePositiveBit degree = (degree != 0) := by
  by_cases zero : degree = 0 <;> simp [layerDegreePositiveBit, zero]

theorem layer_refined_production_plain_zero_cohort_population (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (cohort : LayerPlacementCohort)
    (zero : ∀ source, LayerRefinedProductionCohortSource plan cohort source → value.degree source = 0) :
    layerPlainPhysicalPopulation (layerPlainCountStateOfPlan frees plan value) cohort false =
      (layerRefinedProductionCohortSourceListing frees plan cohort).elements.length := by
  rw [layer_refined_production_plain_physical_population]
  have masks : (fun source : {source // LayerRefinedProductionCohortSource plan cohort source} =>
      layerDegreePositiveBit (value.degree source.val) = false) = (fun _ => True) := by
    funext source
    rw [zero source.val source.property]
    simp [layerDegreePositiveBit]
  rw [masks, selection_size_constant_test]
  simp

end ReducibleFlow.Formal

