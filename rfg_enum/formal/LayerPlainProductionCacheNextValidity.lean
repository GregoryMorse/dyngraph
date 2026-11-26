module
public import LayerPlainProductionCacheTermination

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- A legal production record preserves the necessary reachable-cache
conditions for every physical emission vector. No historical state or
supported labeled row is needed for this cache-level implication. -/
theorem layer_plain_cache_next_valid (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (chosen : C → Bool) (fresh : Nat) (merged : Bool → Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn) :
    LayerPlainProductionCacheValid focus
      (layerPlainProductionCacheNext cache chosen fresh merged pickedReturn) := by
  constructor
  · intro c hit
    obtain ⟨previous, older⟩ := legal.conesUnplaced c hit
    change (cache.previousCones c || cache.olderCones c) = false
    simp [previous, older]
  · intro a c edge placed
    change chosen c = true ∨ (cache.previousCones c || cache.olderCones c) = true at placed
    change (cache.previousCones a || cache.olderCones a) = true
    rcases placed with selected | before
    · exact Bool.or_eq_true_iff.mpr (legal.conesReady a c edge selected)
    · have oldTarget := Bool.or_eq_true_iff.mp before
      have source := valid.focusOlder a c edge oldTarget
      simp [source]
  · change (if pickedReturn then 2 else cache.returnStatus) ≤ 2
    cases pickedReturn <;> simp [valid.returnBound]
  · rcases legal.nonempty with ⟨c, selected⟩ | returned | physical
    · exact Or.inr (Or.inl ⟨c, selected⟩)
    · exact Or.inr (Or.inr (Or.inr (by simp [layerPlainProductionCacheNext, returned])))
    · exact Or.inr (Or.inr (Or.inl physical))

theorem layer_plain_cache_next_not_first (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (chosen : C → Bool)
    (fresh : Nat) (merged : Bool → Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn) :
    ¬ LayerPlainProductionCacheFirst
      (layerPlainProductionCacheNext cache chosen fresh merged pickedReturn) := by
  intro first
  rcases legal.nonempty with ⟨c, selected⟩ | returned | physical
  · have absent := (first.1 c).1
    change chosen c = false at absent
    have impossible : true = false := selected.symm.trans absent
    cases impossible
  · have notPlaced := first.2.2.2.2
    change (if pickedReturn then 2 else cache.returnStatus) ≠ 2 at notPlaced
    simp [returned] at notPlaced
  · have zero := first.2.1
    change fresh = 0 at zero
    omega

/-- The cache measure vanishes exactly at the literal terminal phase,
including absent and already-placed virtual returns. -/
theorem layer_plain_cache_remaining_zero (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) :
    layerPlainProductionCacheRemaining cones cache = 0 ↔
      LayerPlainProductionCacheTerminal cache := by
  have coneZero :
      (cones.elements.filter (fun c => !(cache.previousCones c || cache.olderCones c))).length = 0 ↔
        ∀ c, cache.previousCones c = true ∨ cache.olderCones c = true := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    constructor
    · intro absent c
      have placed := absent c (cones.complete c)
      cases previous : cache.previousCones c <;> cases older : cache.olderCones c <;> simp_all
    · intro placed c _
      have active := Bool.or_eq_true_iff.mpr (placed c)
      simp [active]
  unfold layerPlainProductionCacheRemaining LayerPlainProductionCacheTerminal
  constructor
  · intro zero
    have conesEmpty :
        (cones.elements.filter (fun c => !(cache.previousCones c || cache.olderCones c))).length = 0 := by omega
    have physicalZero : cache.unplacedPhysical = 0 := by omega
    have notPending : cache.returnStatus ≠ 1 := by
      intro pending
      simp [pending] at zero
    exact ⟨coneZero.mp conesEmpty, physicalZero, notPending⟩
  · rintro ⟨allPlaced, physicalZero, notPending⟩
    rw [coneZero.mpr allPlaced, physicalZero, if_neg notPending]

end ReducibleFlow.Formal

