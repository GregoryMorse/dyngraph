module
public import LayerPlainActualPopulationGuards
public import LayerPlainConeRankNormalization

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Physical free populations exclude the optional virtual-return marker. -/
def layerPlainPhysicalPopulation (state : LayerPlainCountState C)
    (cohort : LayerPlacementCohort) (positive : Bool) : Nat :=
  state.populations ((cohort, false), positive)

def layerPlainPhysicalCohortCount (state : LayerPlainCountState C)
    (cohort : LayerPlacementCohort) : Nat :=
  layerPlainPhysicalPopulation state cohort false + layerPlainPhysicalPopulation state cohort true

def layerPlainVirtualCohortCount (state : LayerPlainCountState C)
    (cohort : LayerPlacementCohort) : Nat :=
  state.populations ((cohort, true), false)

def layerPlainVirtualCount (state : LayerPlainCountState C) : Nat :=
  numericPopulationMarkedCount layerPlainMergedSourceTagListing state.populations (fun tag => tag.fst.snd)

/-- The production statuses are absent, pending, and already placed. -/
def layerPlainReturnStatus (state : LayerPlainCountState C) : Nat :=
  if layerPlainVirtualCount state = 0 then 0
  else if 0 < layerPlainVirtualCohortCount state .unplaced then 1 else 2

theorem layer_plain_guard_forbidden_population_zero (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) (tag : LayerPlainMergedSourceTag)
    (idle : tag.fst.fst = .unplaced ∨ tag.fst.fst = .previous ∨ tag.fst.snd = true)
    (bit : tag.snd = true) : state.populations tag = 0 := by
  by_cases zero : state.populations tag = 0
  · exact zero
  · have positive : 0 < state.populations tag := by omega
    have impossible := (guard tag positive idle).symm.trans bit
    cases impossible

theorem layer_plain_count_guard_idle_invariant (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    LayerIdleSourceCounterInvariant (layerPlainCountPlan state) (layerPlainCountValues state) := by
  intro f idle
  have positive := numeric_population_index_tag_positive layerPlainMergedSourceTagListing state.populations f
  have tagIdle : (layerPlainCountFreeTag state f).fst.fst = .unplaced ∨
      (layerPlainCountFreeTag state f).fst.snd = true := by
    rcases idle with unplaced | virtual
    · have cohort := (layer_placement_cohort_unplaced (layerPlainCountPlan state) (.inr f)).mpr unplaced
      rw [layer_plain_count_free_cohort state f] at cohort
      exact Or.inl cohort
    · exact Or.inr ((layer_plain_count_free_return state f).mp virtual)
  have bit := guard (layerPlainCountFreeTag state f) positive
    (tagIdle.elim Or.inl (fun virtual => Or.inr (Or.inr virtual)))
  constructor
  · change bitValue (layerPlainCountFreeTag state f).snd = 0
    rw [bit]
    rfl
  · rfl

theorem layer_plain_count_guard_previous_degree_zero (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) (f : LayerPlainCountFree state)
    (previous : layerPlacementCohort (layerPlainCountPlan state) (.inr f) = .previous) :
    (layerPlainCountValues state).degree f = 0 := by
  rw [layer_plain_count_free_cohort state f] at previous
  have positive := numeric_population_index_tag_positive layerPlainMergedSourceTagListing state.populations f
  have bit := guard (layerPlainCountFreeTag state f) positive (Or.inr (Or.inl previous))
  change bitValue (layerPlainCountFreeTag state f).snd = 0
  rw [bit]
  rfl

theorem layer_plain_guard_physical_unplaced_positive_zero (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    layerPlainPhysicalPopulation state .unplaced true = 0 :=
  layer_plain_guard_forbidden_population_zero state guard ((.unplaced, false), true) (Or.inl rfl) rfl

theorem layer_plain_guard_physical_previous_positive_zero (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    layerPlainPhysicalPopulation state .previous true = 0 :=
  layer_plain_guard_forbidden_population_zero state guard ((.previous, false), true) (Or.inr (Or.inl rfl)) rfl

theorem layer_plain_guard_virtual_positive_zero (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) (cohort : LayerPlacementCohort) :
    state.populations ((cohort, true), true) = 0 :=
  layer_plain_guard_forbidden_population_zero state guard ((cohort, true), true) (Or.inr (Or.inr rfl)) rfl

theorem layer_plain_guard_virtual_count (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    layerPlainVirtualCount state =
      layerPlainVirtualCohortCount state .unplaced + layerPlainVirtualCohortCount state .previous +
        layerPlainVirtualCohortCount state .older := by
  simp [layerPlainVirtualCount, numericPopulationMarkedCount, layerPlainMergedSourceTagListing,
    productListing, listProduct, layerPlacementCohortListing, boolListing,
    layer_plain_guard_virtual_positive_zero state guard, layerPlainVirtualCohortCount, Nat.add_assoc]

theorem layer_plain_guard_virtual_count_bound (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    layerPlainVirtualCohortCount state .unplaced + layerPlainVirtualCohortCount state .previous +
      layerPlainVirtualCohortCount state .older ≤ 1 := by
  rw [← layer_plain_guard_virtual_count state guard]
  exact state.returnBound

theorem layer_plain_guard_total_count (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    numericPopulationTotal layerPlainMergedSourceTagListing state.populations =
      layerPlainPhysicalCohortCount state .unplaced + layerPlainPhysicalCohortCount state .previous +
        layerPlainPhysicalCohortCount state .older + layerPlainVirtualCount state := by
  rw [layer_plain_guard_virtual_count state guard]
  simp [numericPopulationTotal, layerPlainMergedSourceTagListing,
    productListing, listProduct, layerPlacementCohortListing, boolListing,
    layer_plain_guard_virtual_positive_zero state guard,
    layerPlainPhysicalCohortCount, layerPlainPhysicalPopulation, layerPlainVirtualCohortCount,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem layer_plain_guard_pending_return_status (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    layerPlainReturnStatus state = 1 ↔ 0 < layerPlainVirtualCohortCount state .unplaced := by
  have bound := layer_plain_guard_virtual_count_bound state guard
  have count := layer_plain_guard_virtual_count state guard
  by_cases none : layerPlainVirtualCount state = 0
  · rw [none] at count
    have empty : layerPlainVirtualCohortCount state .unplaced = 0 := by omega
    simp [layerPlainReturnStatus, none, empty]
  · simp [layerPlainReturnStatus, none]
    omega

theorem layer_plain_guard_placed_return_status (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    layerPlainReturnStatus state = 2 ↔
      0 < layerPlainVirtualCohortCount state .previous + layerPlainVirtualCohortCount state .older := by
  have bound := layer_plain_guard_virtual_count_bound state guard
  have count := layer_plain_guard_virtual_count state guard
  by_cases none : layerPlainVirtualCount state = 0
  · rw [none] at count
    have empty : layerPlainVirtualCohortCount state .previous + layerPlainVirtualCohortCount state .older = 0 := by omega
    simp [layerPlainReturnStatus, none, empty]
  · by_cases pending : 0 < layerPlainVirtualCohortCount state .unplaced
    · have empty : layerPlainVirtualCohortCount state .previous + layerPlainVirtualCohortCount state .older = 0 := by omega
      simp [layerPlainReturnStatus, none, pending, empty]
    · have placed : 0 < layerPlainVirtualCohortCount state .previous + layerPlainVirtualCohortCount state .older := by omega
      simp [layerPlainReturnStatus, none, pending, placed]

theorem layer_plain_guard_no_placed_return (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    layerPlainReturnStatus state ≠ 2 ↔
      layerPlainVirtualCohortCount state .previous = 0 ∧ layerPlainVirtualCohortCount state .older = 0 := by
  change (¬ layerPlainReturnStatus state = 2) ↔ _
  rw [layer_plain_guard_placed_return_status state guard]
  omega

theorem layer_plain_guard_return_status_range (state : LayerPlainCountState C) :
    layerPlainReturnStatus state ≤ 2 := by
  unfold layerPlainReturnStatus
  split <;> (try split) <;> omega

end ReducibleFlow.Formal

