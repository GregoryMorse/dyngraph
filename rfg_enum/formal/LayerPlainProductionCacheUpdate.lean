module
public import LayerPlainProductionClassMerge

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

def layerPlainSourceOldTag (tag : LayerPlainSourceTag) : LayerPlainMergedSourceTag :=
  (tag.fst, tag.snd.fst)

theorem layer_plain_source_old_population_projection (populations : LayerPlainSourceTag → Nat)
    (target : LayerPlainMergedSourceTag) :
    (layerPlainSourceTagListing.elements.map (fun tag =>
      if layerPlainSourceOldTag tag = target then populations tag else 0)).sum =
      populations (target.fst, (target.snd, false)) +
        populations (target.fst, (target.snd, true)) := by
  rcases target with ⟨⟨cohort, marked⟩, positive⟩
  cases cohort <;> cases marked <;> cases positive <;>
    simp [layerPlainSourceOldTag, layerPlainSourceTagListing, productListing, listProduct,
      layerPlacementCohortListing, boolListing]

/-- The parent population is the exact sum of its selected and
unselected source fibers. This is a derived finite-fiber identity,
not a numerical cache consistency hypothesis. -/
theorem layer_plain_actual_old_population_split (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (target : LayerPlainMergedSourceTag) :
    (layerPlainCountStateOfPlan frees plan old).populations target =
      layerPlainRawPopulation frees plan selected old (target.fst, (target.snd, false)) +
        layerPlainRawPopulation frees plan selected old (target.fst, (target.snd, true)) := by
  change (tagFiberListing frees
    (layerFreeCohortValueTag plan (fun f => layerDegreePositiveBit (old.degree f))) target).elements.length =
      layerPlainRawPopulation frees plan selected old (target.fst, (target.snd, false)) +
        layerPlainRawPopulation frees plan selected old (target.fst, (target.snd, true))
  have push := finite_tag_population_pushforward frees layerPlainSourceTagListing
    (layerCurrentPlainClass plan selected old) layerPlainSourceOldTag target
  have same : (fun f => layerPlainSourceOldTag (layerCurrentPlainClass plan selected old f)) =
      layerFreeCohortValueTag plan (fun f => layerDegreePositiveBit (old.degree f)) := rfl
  rw [same] at push
  refine push.trans ?_
  calc
    _ = (layerPlainSourceTagListing.elements.map (fun tag =>
      if layerPlainSourceOldTag tag = target then
        layerPlainRawPopulation frees plan selected old tag else 0)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro tag _
      by_cases sameTag : layerPlainSourceOldTag tag = target
      · simp only [if_pos sameTag]
        rfl
      · simp only [if_neg sameTag]
    _ = _ := layer_plain_source_old_population_projection
      (layerPlainRawPopulation frees plan selected old) target

/-- The selected-fresh and still-unplaced cache counts sum to the
actual parent's unplaced physical count. -/
theorem layer_plain_production_fresh_remaining_balance (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F) :
    (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)).unplacedPhysical =
      layerPlainRawPopulation frees plan selected old ((.unplaced, false), (false, true)) +
        layerPlainRawPopulation frees plan selected old ((.unplaced, false), (false, false)) := by
  have split := layer_plain_actual_old_population_split frees plan selected old ((.unplaced, false), false)
  exact split.trans (Nat.add_comm _ _)

theorem layer_plain_supported_successor_unplaced_sub [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    let child := layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix supported chosen selectionMatch
    (layerPlainProductionCacheData child).unplacedPhysical =
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)).unplacedPhysical -
        (layerPlainProductionCacheData child).previousPhysical := by
  have child := layer_plain_supported_successor_physical_cache frees plan selected old valid summary matrix
    supported chosen selectionMatch
  have balance := layer_plain_production_fresh_remaining_balance frees plan selected.val old
  dsimp only at child ⊢
  rw [child.1, child.2.2, balance]
  omega

theorem layer_plain_numerical_successor_cone_cohort (state : LayerPlainCountState C) (chosen : C → Bool)
    (populations : LayerPlainMergedSourceTag → Nat)
    (unplaced : ∀ c, chosen c = true → state.conePosition c = 0)
    (ready : ∀ a c, state.focus a = some c → chosen c = true → 0 < state.conePosition a)
    (cohortSupport : ∀ tag, 0 < populations tag →
      LayerPlainCohortDepthSupport (state.depth + 1) tag.fst.fst)
    (returnBound : numericPopulationMarkedCount layerPlainMergedSourceTagListing populations
      (fun tag => tag.fst.snd) ≤ 1) (c : C) :
    layerPlainCountConeCohort
      (layerPlainCountNumericalSuccessor state chosen populations unplaced ready cohortSupport returnBound) c =
      if chosen c then .previous
      else if layerPlainCountConeCohort state c = .unplaced then .unplaced else .older := by
  have bound := state.coneBounded c
  by_cases hit : chosen c = true
  · simp [layerPlainCountConeCohort, layerPlainCountNumericalSuccessor,
      layerPlainCountSelectedConePosition, hit]
  · by_cases zero : state.conePosition c = 0
    · simp [layerPlainCountConeCohort, layerPlainCountNumericalSuccessor,
        layerPlainCountSelectedConePosition, hit, zero]
    · have notNext : state.conePosition c ≠ state.depth + 1 := by omega
      by_cases previous : state.conePosition c = state.depth <;>
        simp [layerPlainCountConeCohort, layerPlainCountNumericalSuccessor,
          layerPlainCountSelectedConePosition, hit, zero, notNext, previous]

/-- Both cone masks of the numerical cache are exact: newly chosen
cones are previous, while every formerly placed cone becomes older. -/
theorem layer_plain_numerical_successor_cone_cache (state : LayerPlainCountState C) (chosen : C → Bool)
    (populations : LayerPlainMergedSourceTag → Nat)
    (unplaced : ∀ c, chosen c = true → state.conePosition c = 0)
    (ready : ∀ a c, state.focus a = some c → chosen c = true → 0 < state.conePosition a)
    (cohortSupport : ∀ tag, 0 < populations tag →
      LayerPlainCohortDepthSupport (state.depth + 1) tag.fst.fst)
    (returnBound : numericPopulationMarkedCount layerPlainMergedSourceTagListing populations
      (fun tag => tag.fst.snd) ≤ 1) :
    let child := layerPlainCountNumericalSuccessor state chosen populations unplaced ready cohortSupport returnBound
    (layerPlainProductionCacheData child).previousCones = chosen ∧
      (layerPlainProductionCacheData child).olderCones = fun c =>
        (layerPlainProductionCacheData state).previousCones c ||
          (layerPlainProductionCacheData state).olderCones c := by
  constructor
  · funext c
    change decide (layerPlainCountConeCohort _ c = .previous) = chosen c
    rw [layer_plain_numerical_successor_cone_cohort]
    cases hit : chosen c with
    | false => cases layerPlainCountConeCohort state c <;> simp
    | true => simp
  · funext c
    change decide (layerPlainCountConeCohort _ c = .older) =
      (decide (layerPlainCountConeCohort state c = .previous) ||
        decide (layerPlainCountConeCohort state c = .older))
    rw [layer_plain_numerical_successor_cone_cohort]
    cases hit : chosen c with
    | false => cases layerPlainCountConeCohort state c <;> simp
    | true =>
      have zero := unplaced c hit
      simp [layerPlainCountConeCohort, zero]

end ReducibleFlow.Formal

