module
public import LayerPrefixNextPlan
public import LayerPrefixSourceRowSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- The next-layer profile read directly from the current placement
state; selected fresh vertices are not eligible old sources. -/
noncomputable def layerNextIncomingProfile (plan : LayerPrefixPlan C F) (target : Sum C F) :
    LayerIncomingProfile C F where
  forced := fun c => match target with
    | .inl t => plan.focus c = some t
    | .inr _ => False
  previousCones := fun c => 0 < plan.position (.inl c) ∧ plan.position (.inl c) = plan.depth
  previousFrees := fun f => 0 < plan.position (.inr f) ∧ plan.position (.inr f) = plan.depth
  eligibleFrees := fun f => 0 < plan.position (.inr f) ∧ plan.ret ≠ some f
  first := decide (plan.depth = 0)

theorem layer_incoming_profile_ext {first second : LayerIncomingProfile C F}
    (forced : first.forced = second.forced) (cones : first.previousCones = second.previousCones)
    (frees : first.previousFrees = second.previousFrees) (eligible : first.eligibleFrees = second.eligibleFrees)
    (initial : first.first = second.first) : first = second := by
  cases first
  cases second
  cases forced
  cases cones
  cases frees
  cases eligible
  cases initial
  rfl

theorem layer_next_previous_position_iff (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (unplaced : ∀ v, selected v → plan.position v = 0)
    (ready : LayerNextFocusReady plan selected) (source : Sum C F) :
    (0 < (layerPrefixNextPlan plan selected unplaced ready).position source ∧
      (layerPrefixNextPlan plan selected unplaced ready).position source + 1 = plan.depth + 1) ↔
        (0 < plan.position source ∧ plan.position source = plan.depth) := by
  by_cases chosen : selected source
  · rw [layer_prefix_next_selected_position plan selected unplaced ready source chosen, unplaced source chosen]
    omega
  · change (0 < layerPlacementNextPosition plan.position plan.depth selected source ∧
      layerPlacementNextPosition plan.position plan.depth selected source + 1 = plan.depth + 1) ↔ _
    simp only [layerPlacementNextPosition, if_neg chosen]
    omega

theorem layer_next_earlier_position_iff (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (unplaced : ∀ v, selected v → plan.position v = 0)
    (ready : LayerNextFocusReady plan selected) (source : Sum C F) :
    (0 < (layerPrefixNextPlan plan selected unplaced ready).position source ∧
      (layerPrefixNextPlan plan selected unplaced ready).position source < plan.depth + 1) ↔
        0 < plan.position source := by
  by_cases chosen : selected source
  · rw [layer_prefix_next_selected_position plan selected unplaced ready source chosen, unplaced source chosen]
    omega
  · change (0 < layerPlacementNextPosition plan.position plan.depth selected source ∧
      layerPlacementNextPosition plan.position plan.depth selected source < plan.depth + 1) ↔ _
    simp only [layerPlacementNextPosition, if_neg chosen]
    have bound := plan.bounded source
    omega

/-- The state-derived profile is exactly the actual incoming profile in
the constructed next prefix, not an approximation to its edge rules. -/
theorem layer_next_incoming_profile_actual (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (unplaced : ∀ v, selected v → plan.position v = 0)
    (ready : LayerNextFocusReady plan selected) (target : {v : Sum C F // selected v}) :
    layerPrefixProfile (layerPrefixNextPlan plan selected unplaced ready)
      (layerPrefixNextTarget plan selected unplaced ready target) =
        layerNextIncomingProfile plan target.val := by
  apply layer_incoming_profile_ext
  · funext c
    rfl
  · funext c
    apply propext
    change (0 < (layerPrefixNextPlan plan selected unplaced ready).position (.inl c) ∧
      (layerPrefixNextPlan plan selected unplaced ready).position (.inl c) + 1 =
        (layerPrefixNextPlan plan selected unplaced ready).position target.val) ↔ _
    rw [layer_prefix_next_selected_position plan selected unplaced ready target.val target.property]
    exact layer_next_previous_position_iff plan selected unplaced ready (.inl c)
  · funext f
    apply propext
    change (0 < (layerPrefixNextPlan plan selected unplaced ready).position (.inr f) ∧
      (layerPrefixNextPlan plan selected unplaced ready).position (.inr f) + 1 =
        (layerPrefixNextPlan plan selected unplaced ready).position target.val) ↔ _
    rw [layer_prefix_next_selected_position plan selected unplaced ready target.val target.property]
    exact layer_next_previous_position_iff plan selected unplaced ready (.inr f)
  · funext f
    apply propext
    change (0 < (layerPrefixNextPlan plan selected unplaced ready).position (.inr f) ∧
      (layerPrefixNextPlan plan selected unplaced ready).position (.inr f) <
        (layerPrefixNextPlan plan selected unplaced ready).position target.val ∧ plan.ret ≠ some f) ↔
          (0 < plan.position (.inr f) ∧ plan.ret ≠ some f)
    rw [layer_prefix_next_selected_position plan selected unplaced ready target.val target.property]
    constructor
    · rintro ⟨active, earlier, ordinary⟩
      exact ⟨(layer_next_earlier_position_iff plan selected unplaced ready (.inr f)).mp ⟨active, earlier⟩, ordinary⟩
    · rintro ⟨active, ordinary⟩
      have earlier := (layer_next_earlier_position_iff plan selected unplaced ready (.inr f)).mpr active
      exact ⟨earlier.1, earlier.2, ordinary⟩
  · change decide ((layerPrefixNextPlan plan selected unplaced ready).position target.val = 1) =
      decide (plan.depth = 0)
    rw [layer_prefix_next_selected_position plan selected unplaced ready target.val target.property]
    simp

end ReducibleFlow.Formal

