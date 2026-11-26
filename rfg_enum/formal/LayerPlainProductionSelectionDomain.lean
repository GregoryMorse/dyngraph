module
public import LayerPlainProductionFreshMultiplicity
public import LayerSelectionParameterListing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- Independent selection guards, expressed solely in the production
cache, fixed focus map, chosen cone bits, k_f and the return bit.
The no-previous-free signed-zero shortcut is a later restriction. -/
structure LayerPlainProductionSelectionSpec (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) : Prop where
  conesUnplaced : ∀ c, chosen c = true → cache.previousCones c = false ∧ cache.olderCones c = false
  conesReady : ∀ a c, focus a = some c → chosen c = true →
    cache.previousCones a = true ∨ cache.olderCones a = true
  returnPending : pickedReturn = true → cache.returnStatus = 1
  freshBound : fresh ≤ cache.unplacedPhysical
  nonempty : (∃ c, chosen c = true) ∨ pickedReturn = true ∨ 0 < fresh

def layerPlainProductionSelectionKey (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) :
    LayerRawSelectionParameter C :=
  ((fun c => chosen c = true, pickedReturn), fresh)

theorem layer_plain_production_cone_unplaced (state : LayerPlainCountState C) (c : C) :
    state.conePosition c = 0 ↔
      (layerPlainProductionCacheData state).previousCones c = false ∧
        (layerPlainProductionCacheData state).olderCones c = false := by
  have unplaced := layer_placement_cohort_unplaced (layerPlainCountPlan state) (.inl c)
  change layerPlainCountConeCohort state c = .unplaced ↔ state.conePosition c = 0 at unplaced
  rw [← unplaced]
  cases cohort : layerPlainCountConeCohort state c <;>
    simp [layerPlainProductionCacheData, cohort]

theorem layer_plain_production_cone_placed (state : LayerPlainCountState C) (c : C) :
    0 < state.conePosition c ↔
      (layerPlainProductionCacheData state).previousCones c = true ∨
        (layerPlainProductionCacheData state).olderCones c = true := by
  have active := layer_placement_cohort_active (layerPlainCountPlan state) (.inl c)
  change layerPlainCountConeCohort state c ≠ .unplaced ↔ 0 < state.conePosition c at active
  rw [← active]
  cases cohort : layerPlainCountConeCohort state c <;>
    simp [layerPlainProductionCacheData, cohort]

theorem layer_plain_pending_return_tag_iff (plan : LayerPrefixPlan C F)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old) (f : F) :
    layerFreeCohortValueTag plan (fun g => layerDegreePositiveBit (old.degree g)) f =
      ((.unplaced, true), false) ↔ plan.ret = some f ∧ plan.position (.inr f) = 0 := by
  constructor
  · intro named
    have cohort := congrArg (fun tag => tag.fst.fst) named
    have marked := congrArg (fun tag => tag.fst.snd) named
    change layerPlacementCohort plan (.inr f) = .unplaced at cohort
    change decide (plan.ret = some f) = true at marked
    exact ⟨of_decide_eq_true marked,
      (layer_placement_cohort_unplaced plan (.inr f)).mp cohort⟩
  · intro allowed
    have cohort := (layer_placement_cohort_unplaced plan (.inr f)).mpr allowed.2
    have zero := (valid f (Or.inl allowed.2)).1
    simp [layerFreeCohortValueTag, layerFreeCohortTag, layerDegreePositiveBit,
      cohort, allowed.1, zero]

theorem layer_plain_production_pending_return (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations) :
    (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)).returnStatus = 1 ↔
      ∃ f, plan.ret = some f ∧ plan.position (.inr f) = 0 := by
  dsimp only [layerPlainProductionCacheData]
  rw [layer_plain_guard_pending_return_status _ guard]
  change 0 < (tagFiberListing frees
    (layerFreeCohortValueTag plan (fun f => layerDegreePositiveBit (old.degree f)))
      ((.unplaced, true), false)).elements.length ↔ _
  constructor
  · intro positive
    obtain ⟨f, named⟩ := finite_tag_positive_fiber_witness frees
      (layerFreeCohortValueTag plan (fun f => layerDegreePositiveBit (old.degree f)))
        ((.unplaced, true), false) positive
    exact ⟨f, (layer_plain_pending_return_tag_iff plan old valid f).mp named⟩
  · rintro ⟨f, named⟩
    exact finite_listing_positive _ ⟨f, (layer_plain_pending_return_tag_iff plan old valid f).mpr named⟩

/-- Exact equivalence of the earlier necessary-and-sufficient selection
grammar with the numeric production cache guards. This does not use a
chosen literal fresh subset to decide feasibility. -/
theorem layer_plain_production_selection_spec_iff (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) :
    LayerSelectionParameterSpec frees plan (layerPlainProductionSelectionKey chosen fresh pickedReturn) ↔
      LayerPlainProductionSelectionSpec plan.focus
        (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) chosen fresh pickedReturn := by
  constructor
  · intro spec
    refine ⟨?_, ?_, ?_, ?_, spec.nonempty⟩
    · intro c hit
      exact (layer_plain_production_cone_unplaced (layerPlainCountStateOfPlan frees plan old) c).mp
        (spec.conesUnplaced c hit)
    · intro a c edge hit
      exact (layer_plain_production_cone_placed (layerPlainCountStateOfPlan frees plan old) a).mp
        (spec.conesReady a c edge hit)
    · intro hit
      exact (layer_plain_production_pending_return frees plan old valid guard).mpr (spec.returnUnplaced hit)
    · rw [layer_plain_production_unplaced_selection_count frees plan old valid]
      exact spec.freshBound
  · intro spec
    refine ⟨?_, ?_, ?_, ?_, spec.nonempty⟩
    · intro c hit
      exact (layer_plain_production_cone_unplaced (layerPlainCountStateOfPlan frees plan old) c).mpr
        (spec.conesUnplaced c hit)
    · intro a c edge hit
      exact (layer_plain_production_cone_placed (layerPlainCountStateOfPlan frees plan old) a).mpr
        (spec.conesReady a c edge hit)
    · intro hit
      exact (layer_plain_production_pending_return frees plan old valid guard).mp (spec.returnPending hit)
    · rw [← layer_plain_production_unplaced_selection_count frees plan old valid]
      exact spec.freshBound

theorem layer_plain_production_selection_realized_iff (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) :
    (∃ selected : LayerNextSelection plan,
      layerFreshSelectionKey frees plan selected = layerPlainProductionSelectionKey chosen fresh pickedReturn) ↔
        LayerPlainProductionSelectionSpec plan.focus
          (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) chosen fresh pickedReturn :=
  (layer_selection_parameter_realized_iff frees plan _).trans
    (layer_plain_production_selection_spec_iff frees plan old valid guard chosen fresh pickedReturn)

theorem layer_plain_production_all_true (cones : FiniteListing C) (test : C → Bool) :
    cones.elements.all test = true ↔ ∀ c, test c = true := by
  rw [List.all_eq_true]
  constructor
  · intro all c
    exact all c (cones.complete c)
  · intro all c _
    exact all c

theorem layer_plain_production_any_true (cones : FiniteListing C) (test : C → Bool) :
    cones.elements.any test = true ↔ ∃ c, test c = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, _, hit⟩
    exact ⟨c, hit⟩
  · rintro ⟨c, hit⟩
    exact ⟨c, cones.complete c, hit⟩

/-- Computable cache-only feasibility check for an independent bounded
cone-mask/k_f/return record. No ordinary free-label enumeration occurs. -/
def layerPlainProductionSelectionCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) : Bool :=
  (cones.elements.all (fun c => decide (chosen c = true →
    cache.previousCones c = false ∧ cache.olderCones c = false))) &&
  ((cones.elements.all (fun a => cones.elements.all (fun c =>
    decide (focus a = some c → chosen c = true →
      cache.previousCones a = true ∨ cache.olderCones a = true)))) &&
  (decide (pickedReturn = true → cache.returnStatus = 1) &&
  (decide (fresh ≤ cache.unplacedPhysical) &&
    (cones.elements.any chosen || (pickedReturn || decide (0 < fresh))))))

theorem layer_plain_production_selection_check_iff [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) :
    layerPlainProductionSelectionCheck cones focus cache chosen fresh pickedReturn = true ↔
      LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn := by
  simp only [layerPlainProductionSelectionCheck, Bool.and_eq_true, Bool.or_eq_true,
    layer_plain_production_all_true, layer_plain_production_any_true, decide_eq_true_eq]
  constructor
  · rintro ⟨unplaced, ready, pending, bounded, nonempty⟩
    exact ⟨unplaced, ready, pending, bounded, nonempty⟩
  · intro spec
    exact ⟨spec.conesUnplaced, spec.conesReady, spec.returnPending, spec.freshBound, spec.nonempty⟩

/-- The numeric Boolean check is necessary and sufficient for a literal
legal selection with this key; it is not only a pruning heuristic. -/
theorem layer_plain_production_selection_check_realized [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) :
    layerPlainProductionSelectionCheck cones plan.focus
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) chosen fresh pickedReturn = true ↔
        ∃ selected : LayerNextSelection plan,
          layerFreshSelectionKey frees plan selected = layerPlainProductionSelectionKey chosen fresh pickedReturn :=
  (layer_plain_production_selection_check_iff cones plan.focus _ chosen fresh pickedReturn).trans
    (layer_plain_production_selection_realized_iff frees plan old valid guard chosen fresh pickedReturn).symm

end ReducibleFlow.Formal

