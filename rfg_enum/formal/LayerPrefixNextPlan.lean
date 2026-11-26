module
public import LayerPlacementTermination
public import LayerPrefixGraph

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- The literal next-layer cone readiness test: every forced focus
predecessor of a selected cone has already been placed. -/
def LayerNextFocusReady (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) : Prop :=
  ∀ a c, plan.focus a = some c → selected (.inl c) → 0 < plan.position (.inl a)

noncomputable def layerPrefixNextPlan (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0)
    (ready : LayerNextFocusReady plan selected) : LayerPrefixPlan C F where
  focus := plan.focus
  acyclic := plan.acyclic
  position := layerPlacementNextPosition plan.position plan.depth selected
  depth := plan.depth + 1
  bounded := by
    intro v
    by_cases chosen : selected v
    · rw [layer_placement_selected_rank _ _ _ v chosen]
      exact Nat.le_refl _
    · simp only [layerPlacementNextPosition, if_neg chosen]
      have oldBound := plan.bounded v
      omega
  ret := plan.ret
  focusEarlier := by
    intro a c edge targetActive
    by_cases targetChosen : selected (.inl c)
    · have sourceActive := ready a c edge targetChosen
      have sourceOld := layer_placement_keeps_placed plan.position plan.depth selected unplaced (.inl a) sourceActive
      rw [sourceOld]
      rw [layer_placement_selected_rank plan.position plan.depth selected (.inl c) targetChosen]
      have sourceBound := plan.bounded (.inl a)
      exact ⟨sourceActive, by omega⟩
    · have targetOld : layerPlacementNextPosition plan.position plan.depth selected (.inl c) =
          plan.position (.inl c) := by simp [layerPlacementNextPosition, targetChosen]
      rw [targetOld] at targetActive
      have oldEarlier := plan.focusEarlier a c edge targetActive
      rw [layer_placement_keeps_placed plan.position plan.depth selected unplaced (.inl a) oldEarlier.1, targetOld]
      exact oldEarlier

theorem layer_prefix_next_selected_position (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (v : Sum C F) (chosen : selected v) :
    (layerPrefixNextPlan plan selected unplaced ready).position v = plan.depth + 1 :=
  layer_placement_selected_rank plan.position plan.depth selected v chosen

theorem layer_prefix_next_placed_position (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (v : Sum C F) (active : 0 < plan.position v) :
    (layerPrefixNextPlan plan selected unplaced ready).position v = plan.position v :=
  layer_placement_keeps_placed plan.position plan.depth selected unplaced v active

def layerPrefixNextTarget (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (target : {v : Sum C F // selected v}) :
    LayerPlacedNode (layerPrefixNextPlan plan selected unplaced ready) :=
  ⟨target.val, by
    rw [layer_prefix_next_selected_position plan selected unplaced ready target.val target.property]
    omega⟩

theorem layer_prefix_next_remaining_balance (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected) :
    layerPlacementRemaining (sumListing cones frees) plan.position =
      selectionSize (sumListing cones frees).elements selected +
        layerPlacementRemaining (sumListing cones frees)
          (layerPrefixNextPlan plan selected unplaced ready).position :=
  layer_placement_remaining_balance (sumListing cones frees) plan.position plan.depth selected unplaced

theorem layer_prefix_next_nonempty_decreases (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (nonempty : ∃ v, selected v) :
    layerPlacementRemaining (sumListing cones frees)
      (layerPrefixNextPlan plan selected unplaced ready).position <
        layerPlacementRemaining (sumListing cones frees) plan.position :=
  layer_placement_nonempty_decreases (sumListing cones frees) plan.position plan.depth selected unplaced nonempty

end ReducibleFlow.Formal

