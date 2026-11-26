module
public import LayerPlainProductionBothActualTransition
public import LayerPlainProductionCacheFuture
public import LayerPlainProductionSelectionDomain

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Literal six-field initial-phase predicate, independent of a
historical depth or vertex representative. -/
def LayerPlainProductionCacheFirst (cache : LayerPlainProductionCacheData C) : Prop :=
  (∀ c, cache.previousCones c = false ∧ cache.olderCones c = false) ∧
    cache.previousPhysical = 0 ∧ cache.olderPhysical false = 0 ∧
      cache.olderPhysical true = 0 ∧ cache.returnStatus ≠ 2

def layerPlainProductionCacheFirstCheck (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Bool :=
  cones.elements.all (fun c => decide (cache.previousCones c = false ∧ cache.olderCones c = false)) &&
    decide (cache.previousPhysical = 0 ∧ cache.olderPhysical false = 0 ∧
      cache.olderPhysical true = 0 ∧ cache.returnStatus ≠ 2)

theorem layer_plain_cache_first_check_iff (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) :
    layerPlainProductionCacheFirstCheck cones cache = true ↔ LayerPlainProductionCacheFirst cache := by
  simp only [layerPlainProductionCacheFirstCheck, LayerPlainProductionCacheFirst,
    Bool.and_eq_true, layer_plain_production_all_true, decide_eq_true_eq]

/-- Necessary reachable-cache conditions. In particular, an arbitrary
old population with no newest node is not silently treated as reachable. -/
structure LayerPlainProductionCacheValid (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) : Prop where
  disjoint : ∀ c, cache.previousCones c = true → cache.olderCones c = false
  focusOlder : ∀ a c, focus a = some c →
    (cache.previousCones c = true ∨ cache.olderCones c = true) → cache.olderCones a = true
  returnBound : cache.returnStatus ≤ 2
  occupied : LayerPlainProductionCacheFirst cache ∨ (∃ c, cache.previousCones c = true) ∨
    0 < cache.previousPhysical ∨ cache.returnStatus = 2

theorem layer_plain_actual_cache_unplaced (state : LayerPlainCountState C) (c : C) :
    (layerPlainProductionCacheData state).previousCones c = false ∧
      (layerPlainProductionCacheData state).olderCones c = false ↔
        layerPlainCountConeCohort state c = .unplaced := by
  cases cohort : layerPlainCountConeCohort state c <;> simp [layerPlainProductionCacheData, cohort]

theorem layer_plain_actual_cache_first (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    LayerPlainProductionCacheFirst (layerPlainProductionCacheData state) ↔ LayerPlainProductionFirst state := by
  unfold LayerPlainProductionCacheFirst LayerPlainProductionFirst
  dsimp only [layerPlainProductionCacheData]
  constructor
  · rintro ⟨masks, previousZero, olderZero, olderOne, returns⟩
    refine ⟨fun c => (layer_plain_actual_cache_unplaced state c).mp (masks c), ?_, ?_, returns⟩
    · change layerPlainPhysicalPopulation state .previous false = 0 at previousZero
      unfold layerPlainPhysicalCohortCount
      rw [previousZero, layer_plain_guard_physical_previous_positive_zero state guard]
    · change layerPlainPhysicalPopulation state .older false = 0 at olderZero
      change layerPlainPhysicalPopulation state .older true = 0 at olderOne
      unfold layerPlainPhysicalCohortCount
      rw [olderZero, olderOne]
  · rintro ⟨cones, previousEmpty, olderEmpty, returns⟩
    have previousZero := layer_plain_guard_physical_previous_positive_zero state guard
    change layerPlainPhysicalPopulation state .previous false + layerPlainPhysicalPopulation state .previous true = 0
      at previousEmpty
    change layerPlainPhysicalPopulation state .older false + layerPlainPhysicalPopulation state .older true = 0
      at olderEmpty
    refine ⟨fun c => (layer_plain_actual_cache_unplaced state c).mpr (cones c), ?_, ?_, ?_, returns⟩
    · change layerPlainPhysicalPopulation state .previous false = 0
      omega
    · change layerPlainPhysicalPopulation state .older false = 0
      omega
    · change layerPlainPhysicalPopulation state .older true = 0
      omega

theorem layer_plain_actual_cache_occupied (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state) :
    LayerPlainProductionCacheFirst (layerPlainProductionCacheData state) ∨
      (∃ c, (layerPlainProductionCacheData state).previousCones c = true) ∨
      0 < (layerPlainProductionCacheData state).previousPhysical ∨
      (layerPlainProductionCacheData state).returnStatus = 2 := by
  rcases occupied with initial | ⟨c, previous⟩ | ⟨tag, previous, positive⟩
  · exact Or.inl ((layer_plain_actual_cache_first state guard).mpr
      ((layer_plain_production_first_iff state guard (Or.inl initial)).mpr initial))
  · exact Or.inr (Or.inl ⟨c, by simp [layerPlainProductionCacheData, previous]⟩)
  · rcases tag with ⟨⟨cohort, marked⟩, bit⟩
    change cohort = .previous at previous
    subst cohort
    have bitZero := guard ((.previous, marked), bit) positive (Or.inr (Or.inl rfl))
    change bit = false at bitZero
    subst bit
    cases marked with
    | false =>
      refine Or.inr (Or.inr (Or.inl ?_))
      change 0 < layerPlainPhysicalPopulation state .previous false
      exact positive
    | true =>
      apply Or.inr
      apply Or.inr
      apply Or.inr
      change layerPlainReturnStatus state = 2
      apply (layer_plain_guard_placed_return_status state guard).mpr
      change 0 < layerPlainVirtualCohortCount state .previous at positive
      omega

/-- Every guarded occupied count state produces a valid six-field
cache. Occupancy and the focus-order condition are derived, not guessed. -/
theorem layer_plain_actual_cache_valid (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state) :
    LayerPlainProductionCacheValid state.focus (layerPlainProductionCacheData state) := by
  constructor
  · intro c chosen
    change decide (layerPlainCountConeCohort state c = .previous) = true at chosen
    have previous := of_decide_eq_true chosen
    simp [layerPlainProductionCacheData, previous]
  · intro a c edge target
    change decide (layerPlainCountConeCohort state c = .previous) = true ∨
      decide (layerPlainCountConeCohort state c = .older) = true at target
    have active : layerPlainCountConeCohort state c ≠ .unplaced := by
      rcases target with previous | older
      · have same := of_decide_eq_true previous
        rw [same]
        decide
      · have same := of_decide_eq_true older
        rw [same]
        decide
    have source := layer_plain_count_focus_source_older state a c edge active
    simp [layerPlainProductionCacheData, source]
  · exact layer_plain_guard_return_status_range state
  · exact layer_plain_actual_cache_occupied state guard occupied

end ReducibleFlow.Formal

