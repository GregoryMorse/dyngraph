module
public import LayerRefinedProductionRelevantSourceTags

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

theorem layer_refined_production_relevant_virtual_population (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (cohort : LayerPlacementCohort) (output : Nat × Bool) :
    (tagFiberListing frees (layerRefinedProductionRelevantSourceTag plan value) ((cohort, true), output)).elements.length =
      if output = (0, false) then
        if cohort = .unplaced then (if layerRefinedProductionLiteralReturnStatus plan = 1 then 1 else 0)
        else if cohort = .older then (if layerRefinedProductionLiteralReturnStatus plan = 2 then 1 else 0)
        else 0
      else 0 := by
  change (subtypeListing frees (fun source =>
    layerRefinedProductionRelevantSourceTag plan value source = ((cohort, true), output))).elements.length = _
  rw [selection_size_listing]
  cases named : plan.ret with
  | none =>
    have absent : ∀ source, ¬ layerRefinedProductionRelevantSourceTag plan value source = ((cohort, true), output) := by
      intro source same
      have marked := (layer_refined_production_relevant_virtual_tag plan value idle cohort output source).mp same
      rw [named] at marked
      cases marked.1
    rw [(selection_size_zero_iff_absent frees _).mpr absent]
    simp [layerRefinedProductionLiteralReturnStatus, named]
  | some ret =>
    have unique : ∀ first second,
        layerRefinedProductionRelevantSourceTag plan value first = ((cohort, true), output) →
        layerRefinedProductionRelevantSourceTag plan value second = ((cohort, true), output) → first = second := by
      intro first second a b
      have firstName := (layer_refined_production_relevant_virtual_tag plan value idle cohort output first).mp a
      have secondName := (layer_refined_production_relevant_virtual_tag plan value idle cohort output second).mp b
      exact Option.some.inj (firstName.1.symm.trans secondName.1)
    have witness :
        (∃ source, layerRefinedProductionRelevantSourceTag plan value source = ((cohort, true), output)) ↔
        (if plan.position (.inr ret) = 0 then LayerPlacementCohort.unplaced else .older) = cohort ∧ output = (0, false) := by
      constructor
      · rintro ⟨source, same⟩
        have marked := (layer_refined_production_relevant_virtual_tag plan value idle cohort output source).mp same
        have sourceName : source = ret := Option.some.inj (marked.1.symm.trans named)
        subst source
        exact marked.2
      · intro hit
        exact ⟨ret, (layer_refined_production_relevant_virtual_tag plan value idle cohort output ret).mpr ⟨named, hit⟩⟩
    rw [selection_size_unique_bit_indicator frees _ unique, bit_value_decide, witness]
    by_cases unplaced : plan.position (.inr ret) = 0
    · cases cohort <;> by_cases zero : output = (0, false) <;>
        simp [layerRefinedProductionLiteralReturnStatus, named, unplaced, zero]
    · cases cohort <;> by_cases zero : output = (0, false) <;>
        simp [layerRefinedProductionLiteralReturnStatus, named, unplaced, zero]

theorem layer_refined_production_relevant_zero_physical_population (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (cohort : LayerPlacementCohort)
    (zero : ∀ source, LayerRefinedProductionCohortSource plan cohort source →
      value.degree source = 0 ∧ value.returnShots source = 0) (output : Nat × Bool) :
    (tagFiberListing frees (layerRefinedProductionRelevantSourceTag plan value) ((cohort, false), output)).elements.length =
      if output = (0, false) then (layerRefinedProductionCohortSourceListing frees plan cohort).elements.length else 0 := by
  rw [layer_refined_production_relevant_physical_population]
  have tags : ∀ source : {source // LayerRefinedProductionCohortSource plan cohort source},
      layerRefinedProductionTrackedSourceTag value source.val = (0, false) := by
    intro source
    have counters := zero source.val source.property
    simp [layerRefinedProductionTrackedSourceTag, counters.1, counters.2]
  have masks : (fun source : {source // LayerRefinedProductionCohortSource plan cohort source} =>
      layerRefinedProductionTrackedSourceTag value source.val = output) = (fun _ => (0, false) = output) := by
    funext source
    rw [tags source]
  rw [masks, selection_size_constant_test]
  by_cases same : output = (0, false) <;> simp [same, eq_comm]

/-- Arithmetic reconstruction of every reduced whole-counter fiber
from the six numerical cache fields. The virtual return never enters
the physical class dictionary. -/
def layerRefinedProductionCacheRelevantPopulation (cache : LayerRefinedProductionCacheData C) :
    LayerRefinedProductionRelevantTag → Nat
  | ((.unplaced, false), output) => if output = (0, false) then cache.unplacedPhysical else 0
  | ((.previous, false), output) => if output = (0, false) then cache.previousPhysical else 0
  | ((.older, false), output) => layerRefinedProductionClassHistogram cache.olderPhysical output
  | ((.unplaced, true), output) => if output = (0, false) then (if cache.returnStatus = 1 then 1 else 0) else 0
  | ((.previous, true), _) => 0
  | ((.older, true), output) => if output = (0, false) then (if cache.returnStatus = 2 then 1 else 0) else 0

theorem layer_refined_production_prefix_relevant_population (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) (target : LayerRefinedProductionRelevantTag) :
    (tagFiberListing frees (layerRefinedProductionRelevantSourceTag plan value) target).elements.length =
      layerRefinedProductionCacheRelevantPopulation cache target := by
  rcases target with ⟨⟨cohort, marked⟩, output⟩
  cases marked with
  | false =>
    cases cohort with
    | unplaced =>
      rw [layer_refined_production_relevant_zero_physical_population frees plan value .unplaced
        (fun source physical => idle source (Or.inl ((layer_placement_cohort_unplaced plan (.inr source)).mp physical.2)))]
      rw [← rep.unplacedPhysical]
      rfl
    | previous =>
      rw [layer_refined_production_relevant_zero_physical_population frees plan value .previous
        (fun source physical => rep.previousZero source physical.2)]
      rw [← rep.previousPhysical]
      rfl
    | older =>
      rw [layer_refined_production_relevant_physical_population]
      exact rep.olderPhysical output
  | true =>
    rw [layer_refined_production_relevant_virtual_population frees plan value idle,
      ← rep.returnStatus]
    cases cohort <;> simp [layerRefinedProductionCacheRelevantPopulation]

end ReducibleFlow.Formal

