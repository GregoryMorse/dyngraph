module
public import LayerRefinedProductionCanonicalPlan

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

theorem layer_refined_canonical_previous_source_depth (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) (source : Fin cache.previousPhysical) :
    1 < layerPlainProductionCanonicalDepth cones (layerRefinedProductionCachePlain cache) := by
  have positive : 0 < cache.previousPhysical := Nat.lt_of_le_of_lt (Nat.zero_le source.val) source.isLt
  have nonfirst : layerPlainProductionCacheFirstCheck cones (layerRefinedProductionCachePlain cache) ≠ true := by
    intro first
    have zero := ((layer_plain_cache_first_check_iff cones (layerRefinedProductionCachePlain cache)).mp first).2.1
    change cache.previousPhysical = 0 at zero
    omega
  rw [layerPlainProductionCanonicalDepth, if_neg nonfirst]
  omega

theorem layer_refined_canonical_returned_depth (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) (placed : cache.returnStatus = 2) :
    1 < layerPlainProductionCanonicalDepth cones (layerRefinedProductionCachePlain cache) := by
  have nonfirst : layerPlainProductionCacheFirstCheck cones (layerRefinedProductionCachePlain cache) ≠ true := by
    intro first
    have absent := ((layer_plain_cache_first_check_iff cones (layerRefinedProductionCachePlain cache)).mp first).2.2.2.2
    exact absent placed
  rw [layerPlainProductionCanonicalDepth, if_neg nonfirst]
  omega

theorem layer_refined_canonical_virtual_source_present (cache : LayerRefinedProductionCacheData C)
    (source : Fin (layerRefinedCanonicalVirtualCount cache)) :
    cache.returnStatus = 1 ∨ cache.returnStatus = 2 := by
  by_cases present : cache.returnStatus = 1 ∨ cache.returnStatus = 2
  · exact present
  · have impossible := source.isLt
    simp only [layerRefinedCanonicalVirtualCount, if_neg present] at impossible
    omega

theorem layer_refined_canonical_tracked_tag (cache : LayerRefinedProductionCacheData C)
    (source : LayerRefinedCanonicalSource cache) :
    layerRefinedProductionTrackedSourceTag (layerRefinedCanonicalValues cache) source =
      (layerRefinedCanonicalSourceTag cache source).snd := by
  apply Prod.ext
  · rfl
  · cases shot : (layerRefinedCanonicalSourceTag cache source).snd.snd <;>
      simp [layerRefinedProductionTrackedSourceTag, layerRefinedCanonicalValues, shot, bitValue]

section
variable [DecidableEq C] (cones : FiniteListing C)
  (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
  (cache : LayerRefinedProductionCacheData C)
  (valid : LayerPlainProductionCacheValid focus (layerRefinedProductionCachePlain cache))

local notation "plan" => layerRefinedCanonicalPlan cones focus acyclic cache valid
local notation "value" => layerRefinedCanonicalValues cache

theorem layer_refined_canonical_idle : LayerIdleSourceCounterInvariant plan value := by
  intro source idle
  cases source with
  | inl source => simp [layerRefinedCanonicalValues, layerRefinedCanonicalSourceTag, bitValue]
  | inr source =>
    cases source with
    | inl source =>
      rcases idle with zero | named
      · change (1 : Nat) = 0 at zero
        omega
      · have marker := (layer_refined_canonical_return_marker cache (.inr (.inl source))).mp named
        simp [layerRefinedCanonicalSourceTag] at marker
    | inr source =>
      cases source with
      | inl source => simp [layerRefinedCanonicalValues, layerRefinedCanonicalSourceTag, bitValue]
      | inr source =>
        simp [layerRefinedCanonicalValues, layerRefinedCanonicalSourceTag,
          layerRefinedCanonicalVirtualTag, bitValue]

/-- The constructed source word is exactly the literal plan/value tag
map, including the intentional placed-return cohort quotient. -/
theorem layer_refined_canonical_relevant_tag (source : LayerRefinedCanonicalSource cache) :
    layerRefinedProductionRelevantSourceTag plan value source = layerRefinedCanonicalSourceTag cache source := by
  cases source with
  | inl source =>
    have depth := layer_refined_canonical_previous_source_depth cones cache source
    have notZero : layerPlainProductionCanonicalDepth cones (layerRefinedProductionCachePlain cache) ≠ 0 := by omega
    apply (layer_refined_production_relevant_physical_tag plan value .previous (0, false) (.inl source)).mpr
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro named
      have marker := (layer_refined_canonical_return_marker cache (.inl source)).mp named
      simp [layerRefinedCanonicalSourceTag] at marker
    · simp [layerPlacementCohort, layerRefinedCanonicalPlan, layerRefinedCanonicalFreePosition, notZero]
    · exact layer_refined_canonical_tracked_tag cache (.inl source)
  | inr source =>
    cases source with
    | inl source =>
      have depth := layer_refined_canonical_older_source_depth cones cache source
      have notSame : (1 : Nat) ≠ layerPlainProductionCanonicalDepth cones (layerRefinedProductionCachePlain cache) := by omega
      apply (layer_refined_production_relevant_physical_tag plan value .older
        (layerRefinedProductionClassSourceTag cache.olderPhysical source) (.inr (.inl source))).mpr
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro named
        have marker := (layer_refined_canonical_return_marker cache (.inr (.inl source))).mp named
        simp [layerRefinedCanonicalSourceTag] at marker
      · simp [layerPlacementCohort, layerRefinedCanonicalPlan, layerRefinedCanonicalFreePosition, notSame]
      · exact layer_refined_canonical_tracked_tag cache (.inr (.inl source))
    | inr source =>
      cases source with
      | inl source =>
        apply (layer_refined_production_relevant_physical_tag plan value .unplaced (0, false)
          (.inr (.inr (.inl source)))).mpr
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro named
          have marker := (layer_refined_canonical_return_marker cache (.inr (.inr (.inl source)))).mp named
          simp [layerRefinedCanonicalSourceTag] at marker
        · simp [layerPlacementCohort, layerRefinedCanonicalPlan, layerRefinedCanonicalFreePosition]
        · exact layer_refined_canonical_tracked_tag cache (.inr (.inr (.inl source)))
      | inr source =>
        change layerRefinedProductionRelevantSourceTag plan value (.inr (.inr (.inr source))) =
          ((if cache.returnStatus = 1 then .unplaced else .older, true), (0, false))
        apply (layer_refined_production_relevant_virtual_tag plan value
          (layer_refined_canonical_idle cones focus acyclic cache valid) _ _ _).mpr
        refine ⟨(layer_refined_canonical_return_marker cache _).mpr rfl, ?_, rfl⟩
        by_cases pending : cache.returnStatus = 1
        · simp [layerRefinedCanonicalPlan, layerRefinedCanonicalFreePosition, pending]
        · have placed : cache.returnStatus = 2 :=
            (layer_refined_canonical_virtual_source_present cache source).resolve_left pending
          have depth := layer_refined_canonical_returned_depth cones cache placed
          have notZero : layerPlainProductionCanonicalDepth cones (layerRefinedProductionCachePlain cache) ≠ 0 := by omega
          simp [layerRefinedCanonicalPlan, layerRefinedCanonicalFreePosition, pending, notZero]

theorem layer_refined_canonical_relevant_population (output : LayerRefinedProductionRelevantTag) :
    (tagFiberListing (layerRefinedCanonicalSourceListing cache)
      (layerRefinedProductionRelevantSourceTag plan value) output).elements.length =
      layerRefinedProductionCacheRelevantPopulation cache output := by
  rw [funext (layer_refined_canonical_relevant_tag cones focus acyclic cache valid)]
  exact layer_refined_canonical_source_word_fiber cache output

end
end ReducibleFlow.Formal

