module
public import LayerPlainCountPopulationGuards

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z q
variable {C : Type u} {V : Type w} {I : Type z} {J : Type q}

open Classical

/-- Exact class pushforward for arbitrary finite vertex data. No
representative is selected and no bijectivity of the observation is assumed. -/
theorem finite_tag_population_pushforward (vertices : FiniteListing V) (classes : FiniteListing I)
    (tag : V → I) (observe : I → J) (target : J) :
    (tagFiberListing vertices (fun v => observe (tag v)) target).elements.length =
      (classes.elements.map (fun i =>
        if observe i = target then (tagFiberListing vertices tag i).elements.length else 0)).sum := by
  have mask := sum_map_indicator_filter vertices.elements (fun v => observe (tag v)) target 1
  rw [Nat.mul_one] at mask
  have size := selection_size_listing vertices (fun v => observe (tag v) = target)
  change (tagFiberListing vertices (fun v => observe (tag v)) target).elements.length =
    (vertices.elements.filter (fun v => decide (observe (tag v) = target))).length at size
  refine size.trans (mask.symm.trans ?_)
  rw [color_population_weighted_sum vertices classes tag (fun i => if observe i = target then 1 else 0)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases same : observe i = target
  · simp only [if_pos same, Nat.mul_one]
    rfl
  · simp only [if_neg same, Nat.mul_zero]

/-- Physical tags are unchanged. A placed virtual return is assigned
one common tag; its historical previous/older distinction is forgotten. -/
def layerPlainRelevantTag (tag : LayerPlainMergedSourceTag) : LayerPlainMergedSourceTag :=
  if tag.fst.snd then
    ((if tag.fst.fst = .unplaced then .unplaced else .older, true), tag.snd)
  else tag

theorem layer_plain_relevant_tag_marker (tag : LayerPlainMergedSourceTag) :
    (layerPlainRelevantTag tag).fst.snd = tag.fst.snd := by
  cases marked : tag.fst.snd <;> simp [layerPlainRelevantTag, marked]

theorem layer_plain_relevant_tag_positive (tag : LayerPlainMergedSourceTag) :
    (layerPlainRelevantTag tag).snd = tag.snd := by
  cases marked : tag.fst.snd <;> simp [layerPlainRelevantTag, marked]

theorem layer_plain_relevant_tag_physical (tag : LayerPlainMergedSourceTag)
    (physical : tag.fst.snd = false) : layerPlainRelevantTag tag = tag := by
  simp [layerPlainRelevantTag, physical]

theorem layer_plain_relevant_tag_unplaced (tag : LayerPlainMergedSourceTag) :
    (layerPlainRelevantTag tag).fst.fst = .unplaced ↔ tag.fst.fst = .unplaced := by
  rcases tag with ⟨⟨cohort, marked⟩, bit⟩
  cases cohort <;> cases marked <;> simp [layerPlainRelevantTag]

def layerPlainRelevantFreeTag (state : LayerPlainCountState C) (f : LayerPlainCountFree state) :
    LayerPlainMergedSourceTag :=
  layerPlainRelevantTag (layerPlainCountFreeTag state f)

def layerPlainReducedPopulation (state : LayerPlainCountState C) (target : LayerPlainMergedSourceTag) : Nat :=
  (layerPlainMergedSourceTagListing.elements.map
    (fun tag => if layerPlainRelevantTag tag = target then state.populations tag else 0)).sum

theorem layer_plain_relevant_fiber_population (state : LayerPlainCountState C) (target : LayerPlainMergedSourceTag) :
    (tagFiberListing (layerPlainCountFreeListing state) (layerPlainRelevantFreeTag state) target).elements.length =
      layerPlainReducedPopulation state target := by
  have push := finite_tag_population_pushforward (layerPlainCountFreeListing state) layerPlainMergedSourceTagListing
    (layerPlainCountFreeTag state) layerPlainRelevantTag target
  refine push.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro tag _
  have fiber := numeric_population_index_fiber layerPlainMergedSourceTagListing state.populations tag
  change (tagFiberListing (layerPlainCountFreeListing state) (layerPlainCountFreeTag state) tag).elements.length =
    state.populations tag at fiber
  rw [fiber]
  by_cases same : layerPlainRelevantTag tag = target <;> simp [same]

theorem layer_plain_reduced_physical_population (state : LayerPlainCountState C)
    (cohort : LayerPlacementCohort) (bit : Bool) :
    layerPlainReducedPopulation state ((cohort, false), bit) = layerPlainPhysicalPopulation state cohort bit := by
  cases cohort <;> cases bit <;>
    simp [layerPlainReducedPopulation, layerPlainRelevantTag, layerPlainMergedSourceTagListing,
      productListing, listProduct, layerPlacementCohortListing, boolListing, layerPlainPhysicalPopulation]

theorem layer_plain_reduced_pending_population (state : LayerPlainCountState C) (bit : Bool) :
    layerPlainReducedPopulation state ((.unplaced, true), bit) = state.populations ((.unplaced, true), bit) := by
  cases bit <;> simp [layerPlainReducedPopulation, layerPlainRelevantTag, layerPlainMergedSourceTagListing,
    productListing, listProduct, layerPlacementCohortListing, boolListing]

theorem layer_plain_reduced_previous_virtual_zero (state : LayerPlainCountState C) (bit : Bool) :
    layerPlainReducedPopulation state ((.previous, true), bit) = 0 := by
  cases bit <;> simp [layerPlainReducedPopulation, layerPlainRelevantTag, layerPlainMergedSourceTagListing,
    productListing, listProduct, layerPlacementCohortListing, boolListing]

theorem layer_plain_reduced_placed_population (state : LayerPlainCountState C) (bit : Bool) :
    layerPlainReducedPopulation state ((.older, true), bit) =
      state.populations ((.previous, true), bit) + state.populations ((.older, true), bit) := by
  cases bit <;> simp [layerPlainReducedPopulation, layerPlainRelevantTag, layerPlainMergedSourceTagListing,
    productListing, listProduct, layerPlacementCohortListing, boolListing]

/-- The three-valued return status recovers the exact marker population,
not merely a predicate, because the marker count is at most one. -/
theorem layer_plain_pending_population_from_status (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    layerPlainVirtualCohortCount state .unplaced = if layerPlainReturnStatus state = 1 then 1 else 0 := by
  have bound := layer_plain_guard_virtual_count_bound state guard
  by_cases positive : 0 < layerPlainVirtualCohortCount state .unplaced
  · have one : layerPlainVirtualCohortCount state .unplaced = 1 := by omega
    have status := (layer_plain_guard_pending_return_status state guard).mpr positive
    simp [one, status]
  · have zero : layerPlainVirtualCohortCount state .unplaced = 0 := by omega
    have status : layerPlainReturnStatus state ≠ 1 :=
      fun hit => positive ((layer_plain_guard_pending_return_status state guard).mp hit)
    simp [zero, status]

theorem layer_plain_placed_population_from_status (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    layerPlainVirtualCohortCount state .previous + layerPlainVirtualCohortCount state .older =
      if layerPlainReturnStatus state = 2 then 1 else 0 := by
  have bound := layer_plain_guard_virtual_count_bound state guard
  by_cases positive : 0 < layerPlainVirtualCohortCount state .previous + layerPlainVirtualCohortCount state .older
  · have one : layerPlainVirtualCohortCount state .previous + layerPlainVirtualCohortCount state .older = 1 := by omega
    have status := (layer_plain_guard_placed_return_status state guard).mpr positive
    rw [one, if_pos status]
  · have zero : layerPlainVirtualCohortCount state .previous + layerPlainVirtualCohortCount state .older = 0 := by omega
    have status : layerPlainReturnStatus state ≠ 2 :=
      fun hit => positive ((layer_plain_guard_placed_return_status state guard).mp hit)
    rw [zero, if_neg status]

end ReducibleFlow.Formal

