module
public import LayerRefinedProductionCanonicalTags
public import LayerRefinedProductionCacheValidity

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

section
variable [DecidableEq C] (cones : FiniteListing C)
  (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
  (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
  (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)

local notation "plan" => layerRefinedCanonicalPlan cones focus acyclic cache valid.plain
local notation "value" => layerRefinedCanonicalValues cache
local notation "frees" => layerRefinedCanonicalSourceListing cache

theorem layer_refined_canonical_cone_cohort (cone : C) :
    layerPlacementCohort plan (.inl cone) =
      layerPlainProductionCanonicalCohort (layerRefinedProductionCachePlain cache) cone :=
  layer_plain_cache_canonical_cone_cohort cones focus acyclic (layerRefinedProductionCachePlain cache) cone

theorem layer_refined_canonical_previous_zero : LayerRefinedProductionPreviousZero plan value := by
  intro source previous
  cases source with
  | inl source => simp [layerRefinedCanonicalValues, layerRefinedCanonicalSourceTag, bitValue]
  | inr source =>
    cases source with
    | inl source =>
      have depth := layer_refined_canonical_older_source_depth cones cache source
      have notSame : (1 : Nat) ≠ layerPlainProductionCanonicalDepth cones (layerRefinedProductionCachePlain cache) := by omega
      simp [layerPlacementCohort, layerRefinedCanonicalPlan, layerRefinedCanonicalFreePosition, notSame] at previous
    | inr source =>
      cases source with
      | inl source => simp [layerRefinedCanonicalValues, layerRefinedCanonicalSourceTag, bitValue]
      | inr source =>
        simp [layerRefinedCanonicalValues, layerRefinedCanonicalSourceTag,
          layerRefinedCanonicalVirtualTag, bitValue]

theorem layer_refined_canonical_literal_return_status :
    layerRefinedProductionLiteralReturnStatus plan = cache.returnStatus := by
  have bounded := valid.plain.returnBound
  have statuses : cache.returnStatus = 0 ∨ cache.returnStatus = 1 ∨ cache.returnStatus = 2 := by
    change cache.returnStatus ≤ 2 at bounded
    omega
  rcases statuses with absent | pending | placed
  · simp [layerRefinedProductionLiteralReturnStatus, layerRefinedCanonicalPlan,
      layerRefinedCanonicalReturn, absent]
  · simp [layerRefinedProductionLiteralReturnStatus, layerRefinedCanonicalPlan,
      layerRefinedCanonicalReturn, layerRefinedCanonicalFreePosition, pending]
  · have depth := layer_refined_canonical_returned_depth cones cache placed
    have notZero : layerPlainProductionCanonicalDepth cones (layerRefinedProductionCachePlain cache) ≠ 0 := by omega
    simp [layerRefinedProductionLiteralReturnStatus, layerRefinedCanonicalPlan,
      layerRefinedCanonicalReturn, layerRefinedCanonicalFreePosition, placed, notZero]

/-- All six fields are recovered from a completely explicit reference
prefix. No future representative or existing graph is an input. -/
theorem layer_refined_canonical_prefix_rep : LayerRefinedProductionPrefixRep frees plan value cache := by
  constructor
  · intro cone
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, layer_refined_canonical_cone_cohort cones focus acyclic ownerWidth cache valid cone]
    exact (layer_plain_cache_canonical_previous focus (layerRefinedProductionCachePlain cache) valid.plain cone).symm
  · intro cone
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, layer_refined_canonical_cone_cohort cones focus acyclic ownerWidth cache valid cone]
    exact (layer_plain_cache_canonical_older (layerRefinedProductionCachePlain cache) cone).symm
  · have population := layer_refined_canonical_relevant_population cones focus acyclic cache valid.plain
      ((.previous, false), (0, false))
    rw [layer_refined_production_relevant_zero_physical_population frees plan value .previous
      (fun source physical => layer_refined_canonical_previous_zero cones focus acyclic ownerWidth cache valid
        source physical.2)] at population
    simpa [layerRefinedProductionCacheRelevantPopulation] using population.symm
  · exact layer_refined_canonical_previous_zero cones focus acyclic ownerWidth cache valid
  · intro output
    have population := layer_refined_canonical_relevant_population cones focus acyclic cache valid.plain
      ((.older, false), output)
    rw [layer_refined_production_relevant_physical_population] at population
    exact population
  · have population := layer_refined_canonical_relevant_population cones focus acyclic cache valid.plain
      ((.unplaced, false), (0, false))
    rw [layer_refined_production_relevant_zero_physical_population frees plan value .unplaced
      (fun source physical => layer_refined_canonical_idle cones focus acyclic cache valid.plain source
        (Or.inl ((layer_placement_cohort_unplaced plan (.inr source)).mp physical.2)))] at population
    simpa [layerRefinedProductionCacheRelevantPopulation] using population.symm
  · exact (layer_refined_canonical_literal_return_status cones focus acyclic ownerWidth cache valid).symm

theorem layer_refined_canonical_plain_cache :
    layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value) =
      layerRefinedProductionCachePlain cache :=
  (layer_refined_production_prefix_plain_cache frees plan value
    (layer_refined_canonical_idle cones focus acyclic cache valid.plain) cache
    (layer_refined_canonical_prefix_rep cones focus acyclic ownerWidth cache valid)).symm

end
end ReducibleFlow.Formal

