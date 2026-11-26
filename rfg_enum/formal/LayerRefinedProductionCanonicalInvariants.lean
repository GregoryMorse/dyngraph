module
public import LayerRefinedProductionCanonicalRepresentation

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

include acyclic valid

theorem layer_refined_canonical_return_placed (returned : cache.returnStatus = 2) :
    LayerReturnPlaced plan := by
  have present : cache.returnStatus = 1 ∨ cache.returnStatus = 2 := Or.inr returned
  let source : LayerRefinedCanonicalSource cache :=
    .inr (.inr (.inr ⟨0, by simp [layerRefinedCanonicalVirtualCount, present]⟩))
  have depth := layer_refined_canonical_returned_depth cones cache returned
  refine ⟨source, ?_, ?_⟩
  · simp [layerRefinedCanonicalPlan, layerRefinedCanonicalReturn, present, source]
  · simpa [layerRefinedCanonicalPlan, layerRefinedCanonicalFreePosition, source, returned]
      using Nat.lt_trans (by decide : 0 < 1) depth

/-- The literal older-source word has a return-shot only if the
cache support condition says that the return has already been placed. -/
theorem layer_refined_canonical_older_shot_support
    (source : LayerRefinedProductionClassSource cache.olderPhysical)
    (shot : (layerRefinedProductionClassSourceTag cache.olderPhysical source).snd = true) :
    cache.returnStatus = 2 := by
  have positive := (selection_size_positive_iff_exists
    (layerRefinedProductionClassSourceListing cache.olderPhysical)
    (fun entry => layerRefinedProductionClassSourceTag cache.olderPhysical entry =
      layerRefinedProductionClassSourceTag cache.olderPhysical source)).mpr ⟨source, rfl⟩
  rw [layer_refined_production_class_source_histogram] at positive
  obtain ⟨entry, member, same, mass⟩ :=
    (layer_refined_production_histogram_positive_iff cache.olderPhysical
      (layerRefinedProductionClassSourceTag cache.olderPhysical source)).mp positive
  exact valid.returnSupport entry member mass ((congrArg Prod.snd same).trans shot)

theorem layer_refined_canonical_return_invariant : LayerReturnCounterInvariant plan value := by
  constructor
  · exact ⟨Nat.zero_le _, fun _ => rfl⟩
  · intro source
    constructor
    · change bitValue (layerRefinedCanonicalSourceTag cache source).snd.snd ≤ 1
      cases (layerRefinedCanonicalSourceTag cache source).snd.snd <;> simp [bitValue]
    · intro notPlaced
      cases source with
      | inl source => simp [layerRefinedCanonicalValues, layerRefinedCanonicalSourceTag, bitValue]
      | inr source =>
        cases source with
        | inl source =>
          cases shot : (layerRefinedProductionClassSourceTag cache.olderPhysical source).snd with
          | false => simp [layerRefinedCanonicalValues, layerRefinedCanonicalSourceTag, shot, bitValue]
          | true =>
            have returned := layer_refined_canonical_older_shot_support cones focus acyclic ownerWidth cache valid source shot
            exact False.elim (notPlaced (layer_refined_canonical_return_placed cones focus acyclic ownerWidth cache valid returned))
        | inr source =>
          cases source with
          | inl source => simp [layerRefinedCanonicalValues, layerRefinedCanonicalSourceTag, bitValue]
          | inr source =>
            simp [layerRefinedCanonicalValues, layerRefinedCanonicalSourceTag,
              layerRefinedCanonicalVirtualTag, bitValue]

/-- The latest-node guard is constructed from the cache validity
disjunction. It is not assumed from a past graph or from a future count. -/
theorem layer_refined_canonical_occupied :
    LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value) := by
  classical
  rcases valid.plain.occupied with first | ⟨cone, previous⟩ | physical | returned
  · exact Or.inl ((layer_plain_cache_canonical_depth_initial cones
      (layerRefinedProductionCachePlain cache)).mpr first)
  · apply Or.inr
    apply Or.inl
    refine ⟨cone, ?_⟩
    change layerPlacementCohort plan (.inl cone) = .previous
    rw [layer_refined_canonical_cone_cohort cones focus acyclic ownerWidth cache valid cone]
    exact (layer_plain_cache_canonical_previous focus
      (layerRefinedProductionCachePlain cache) valid.plain cone).mpr previous
  · change 0 < cache.previousPhysical at physical
    let source : LayerRefinedCanonicalSource cache := .inl ⟨0, physical⟩
    let tag := layerFreeCohortValueTag plan (fun f => layerDegreePositiveBit ((value).degree f)) source
    have depth := layer_refined_canonical_previous_source_depth cones cache ⟨0, physical⟩
    have notZero : layerPlainProductionCanonicalDepth cones (layerRefinedProductionCachePlain cache) ≠ 0 := by omega
    have cohort : tag.fst.fst = .previous := by
      simp [tag, source, layerFreeCohortValueTag, layerFreeCohortTag,
        layerPlacementCohort, layerRefinedCanonicalPlan, layerRefinedCanonicalFreePosition, notZero]
    have positive := finite_listing_positive
      (tagFiberListing frees (layerFreeCohortValueTag plan
        (fun f => layerDegreePositiveBit ((value).degree f))) tag) ⟨source, rfl⟩
    exact Or.inr (Or.inr ⟨tag, cohort, positive⟩)
  · change cache.returnStatus = 2 at returned
    obtain ⟨source, named, placed⟩ :=
      layer_refined_canonical_return_placed cones focus acyclic ownerWidth cache valid returned
    let tag := layerFreeCohortValueTag plan (fun f => layerDegreePositiveBit ((value).degree f)) source
    have position : (plan).position (.inr source) = (plan).depth := by
      have marker := (layer_refined_canonical_return_marker cache source).mp named
      cases source with
      | inl source => simp [layerRefinedCanonicalSourceTag] at marker
      | inr source =>
        cases source with
        | inl source => simp [layerRefinedCanonicalSourceTag] at marker
        | inr source =>
          cases source with
          | inl source => simp [layerRefinedCanonicalSourceTag] at marker
          | inr source => simp [layerRefinedCanonicalPlan, layerRefinedCanonicalFreePosition, returned]
    have cohort : tag.fst.fst = .previous :=
      (layer_placement_cohort_previous plan (.inr source)).mpr ⟨placed, position⟩
    have positive := finite_listing_positive
      (tagFiberListing frees (layerFreeCohortValueTag plan
        (fun f => layerDegreePositiveBit ((value).degree f))) tag) ⟨source, rfl⟩
    exact Or.inr (Or.inr ⟨tag, cohort, positive⟩)

end
end ReducibleFlow.Formal

