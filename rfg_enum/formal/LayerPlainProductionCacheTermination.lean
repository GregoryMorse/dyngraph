module
public import LayerPlainProductionCacheSpecification

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- A cache-only remaining-placement measure. Physical populations
already placed, including their positive-degree classes, do not enter it. -/
def layerPlainProductionCacheRemaining (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : Nat :=
  (cones.elements.filter (fun c => !(cache.previousCones c || cache.olderCones c))).length +
    cache.unplacedPhysical + (if cache.returnStatus = 1 then 1 else 0)

def layerPlainProductionSelectedSize (cones : FiniteListing C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) : Nat :=
  (cones.elements.filter chosen).length + fresh + (if pickedReturn then 1 else 0)

/-- Finite Boolean partition, without representatives or a classical
subset enumeration. Selected bits lie in the complement of placed bits. -/
theorem layer_plain_boolean_unplaced_balance (entries : List C)
    (placed chosen : C → Bool) (unplaced : ∀ c, chosen c = true → placed c = false) :
    (entries.filter (fun c => !(placed c))).length =
      (entries.filter chosen).length +
        (entries.filter (fun c => !(chosen c || placed c))).length := by
  induction entries with
  | nil => simp
  | cons c tail ih =>
    have allowed := unplaced c
    cases old : placed c <;> cases picked : chosen c <;>
      simp_all [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem layer_plain_cache_selected_size_positive (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn) :
    0 < layerPlainProductionSelectedSize cones chosen fresh pickedReturn := by
  rcases legal.nonempty with ⟨c, hit⟩ | returned | physical
  · have present : c ∈ cones.elements.filter chosen := by
      simp [List.mem_filter, cones.complete c, hit]
    have positive : 0 < (cones.elements.filter chosen).length :=
      List.length_pos_of_mem present
    unfold layerPlainProductionSelectedSize
    omega
  · simp [layerPlainProductionSelectedSize, returned]
  · unfold layerPlainProductionSelectedSize
    omega

/-- Every legal record has exact numeric depletion, independently of
the physical class-emission output of its supported inner branch. -/
theorem layer_plain_cache_remaining_balance (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (merged : Bool → Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn) :
    layerPlainProductionCacheRemaining cones cache =
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn +
        layerPlainProductionCacheRemaining cones
          (layerPlainProductionCacheNext cache chosen fresh merged pickedReturn) := by
  have coneBalance := layer_plain_boolean_unplaced_balance cones.elements
    (fun c => cache.previousCones c || cache.olderCones c) chosen (by
      intro c hit
      obtain ⟨previous, older⟩ := legal.conesUnplaced c hit
      simp [previous, older])
  have physicalBalance : cache.unplacedPhysical = fresh + (cache.unplacedPhysical - fresh) := by
    have bounded := legal.freshBound
    omega
  unfold layerPlainProductionCacheRemaining layerPlainProductionSelectedSize
  dsimp only [layerPlainProductionCacheNext]
  rw [coneBalance]
  cases hit : pickedReturn with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    omega
  | true =>
    simp [legal.returnPending hit] <;> omega

theorem layer_plain_cache_next_decreases (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (merged : Bool → Nat) (pickedReturn : Bool)
    (legal : LayerPlainProductionSelectionSpec focus cache chosen fresh pickedReturn) :
    layerPlainProductionCacheRemaining cones
      (layerPlainProductionCacheNext cache chosen fresh merged pickedReturn) <
        layerPlainProductionCacheRemaining cones cache := by
  have balance := layer_plain_cache_remaining_balance cones focus cache chosen fresh merged pickedReturn legal
  have positive := layer_plain_cache_selected_size_positive cones focus cache chosen fresh pickedReturn legal
  omega

def LayerPlainProductionCacheSuccessor (focus : C → Option C)
    (current next : LayerPlainProductionCacheData C) : Prop :=
  ∃ chosen fresh merged pickedReturn,
    LayerPlainProductionSelectionSpec focus current chosen fresh pickedReturn ∧
      next = layerPlainProductionCacheNext current chosen fresh merged pickedReturn

theorem layer_plain_cache_successor_decreases (cones : FiniteListing C)
    (focus : C → Option C) (current next : LayerPlainProductionCacheData C)
    (step : LayerPlainProductionCacheSuccessor focus current next) :
    layerPlainProductionCacheRemaining cones next < layerPlainProductionCacheRemaining cones current := by
  obtain ⟨chosen, fresh, merged, pickedReturn, legal, rfl⟩ := step
  exact layer_plain_cache_next_decreases cones focus current chosen fresh merged pickedReturn legal

theorem layer_plain_cache_accessible (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) :
    Acc (fun next current => LayerPlainProductionCacheSuccessor focus current next) cache := by
  have all : ∀ n current, layerPlainProductionCacheRemaining cones current = n →
      Acc (fun next previous => LayerPlainProductionCacheSuccessor focus previous next) current := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current size
      apply Acc.intro
      intro next step
      have decreases := layer_plain_cache_successor_decreases cones focus current next step
      have smaller : layerPlainProductionCacheRemaining cones next < n := by omega
      exact ih (layerPlainProductionCacheRemaining cones next) smaller next rfl
  exact all (layerPlainProductionCacheRemaining cones cache) cache rfl

theorem layer_plain_cache_well_founded (cones : FiniteListing C) (focus : C → Option C) :
    WellFounded (fun (next current : LayerPlainProductionCacheData C) =>
      LayerPlainProductionCacheSuccessor focus current next) :=
  ⟨layer_plain_cache_accessible cones focus⟩

end ReducibleFlow.Formal

