module
public import LayerPlainProductionCacheRemainingActual
public import LayerConePickerGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

def layerPlainProductionForcedPreviousCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (target : C) : Bool :=
  cones.elements.any (fun a => decide (focus a = some target) && cache.previousCones a)

/-- A finite singleton test for the fixed focus predecessor fiber.
This checks the fiber itself, not the number of Boolean mask bits. -/
def layerPlainProductionSingletonForcedCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (target : C) : Bool :=
  cones.elements.any (fun c => decide (focus c = some target) &&
    cones.elements.all (fun a => decide (focus a = some target → a = c)))

def layerPlainProductionCacheConeKind [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (target : C) :
    LayerConePickerKind :=
  if layerPlainProductionForcedPreviousCheck cones focus cache target then
    if layerPlainProductionSingletonForcedCheck cones focus target then .single else .plain
  else .late

theorem layer_plain_cache_previous_cone_position (state : LayerPlainCountState C) (c : C) :
    (layerPlainProductionCacheData state).previousCones c = true ↔
      0 < state.conePosition c ∧ state.conePosition c = state.depth := by
  change decide (layerPlainCountConeCohort state c = .previous) = true ↔ _
  rw [decide_eq_true_eq]
  exact layer_placement_cohort_previous (layerPlainCountPlan state) (.inl c)

theorem layer_plain_cache_forced_previous_check [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (target : C) :
    layerPlainProductionForcedPreviousCheck cones state.focus (layerPlainProductionCacheData state) target = true ↔
      LayerForcedPrevious (layerNextIncomingProfile (layerPlainCountPlan state) (.inl target)) := by
  simp only [layerPlainProductionForcedPreviousCheck, layer_plain_production_any_true,
    Bool.and_eq_true, decide_eq_true_eq]
  change (∃ a, state.focus a = some target ∧ (layerPlainProductionCacheData state).previousCones a = true) ↔
    (∃ a, state.focus a = some target ∧ 0 < state.conePosition a ∧ state.conePosition a = state.depth)
  constructor
  · rintro ⟨a, edge, previous⟩
    exact ⟨a, edge, (layer_plain_cache_previous_cone_position state a).mp previous⟩
  · rintro ⟨a, edge, previous⟩
    exact ⟨a, edge, (layer_plain_cache_previous_cone_position state a).mpr previous⟩

theorem layer_plain_cache_singleton_forced_check [DecidableEq C] (cones : FiniteListing C)
    (plan : LayerPrefixPlan C F) (target : C) :
    layerPlainProductionSingletonForcedCheck cones plan.focus target = true ↔
      LayerSingletonForced (layerNextIncomingProfile plan (.inl target)) := by
  simp only [layerPlainProductionSingletonForcedCheck, layer_plain_production_any_true,
    Bool.and_eq_true, layer_plain_production_all_true, decide_eq_true_eq]
  rfl

/-- All three literal cone technology-cell kinds are recovered from the
cache mask and fixed focus map; no selected free labels are inspected. -/
theorem layer_plain_cache_cone_kind_exact [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (target : C) :
    layerPlainProductionCacheConeKind cones state.focus (layerPlainProductionCacheData state) target =
      layerConePickerKind (layerNextIncomingProfile (layerPlainCountPlan state) (.inl target)) := by
  classical
  have previous := layer_plain_cache_forced_previous_check cones state target
  have singleton := layer_plain_cache_singleton_forced_check cones (layerPlainCountPlan state) target
  unfold layerPlainProductionCacheConeKind layerConePickerKind
  by_cases before :
      layerPlainProductionForcedPreviousCheck cones state.focus (layerPlainProductionCacheData state) target = true
  · have forced := previous.mp before
    by_cases only : layerPlainProductionSingletonForcedCheck cones state.focus target = true
    · have unique := singleton.mp only
      simp [before, forced, only, unique]
    · have notUnique : ¬ LayerSingletonForced (layerNextIncomingProfile (layerPlainCountPlan state) (.inl target)) :=
        fun unique => only (singleton.mpr unique)
      simp [before, forced, only, notUnique]
  · have notForced : ¬ LayerForcedPrevious (layerNextIncomingProfile (layerPlainCountPlan state) (.inl target)) :=
      fun forced => before (previous.mpr forced)
    simp [before, notForced]

end ReducibleFlow.Formal


