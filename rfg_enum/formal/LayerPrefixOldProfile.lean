module
public import LayerNextIncomingProfile

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

def layerPrefixOldTarget (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (target : LayerPlacedNode plan) :
    LayerPlacedNode (layerPrefixNextPlan plan selected unplaced ready) :=
  ⟨target.val, by
    rw [layer_prefix_next_placed_position plan selected unplaced ready target.val target.property]
    exact target.property⟩

theorem layer_old_target_previous_iff (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (source : Sum C F) (target : LayerPlacedNode plan) :
    (0 < (layerPrefixNextPlan plan selected unplaced ready).position source ∧
      (layerPrefixNextPlan plan selected unplaced ready).position source + 1 = plan.position target.val) ↔
        (0 < plan.position source ∧ plan.position source + 1 = plan.position target.val) := by
  by_cases chosen : selected source
  · rw [layer_prefix_next_selected_position plan selected unplaced ready source chosen, unplaced source chosen]
    have bound := plan.bounded target.val
    omega
  · change (0 < layerPlacementNextPosition plan.position plan.depth selected source ∧
      layerPlacementNextPosition plan.position plan.depth selected source + 1 = plan.position target.val) ↔ _
    simp only [layerPlacementNextPosition, if_neg chosen]

theorem layer_old_target_earlier_iff (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (source : Sum C F) (target : LayerPlacedNode plan) :
    (0 < (layerPrefixNextPlan plan selected unplaced ready).position source ∧
      (layerPrefixNextPlan plan selected unplaced ready).position source < plan.position target.val) ↔
        (0 < plan.position source ∧ plan.position source < plan.position target.val) := by
  by_cases chosen : selected source
  · rw [layer_prefix_next_selected_position plan selected unplaced ready source chosen, unplaced source chosen]
    have bound := plan.bounded target.val
    omega
  · change (0 < layerPlacementNextPosition plan.position plan.depth selected source ∧
      layerPlacementNextPosition plan.position plan.depth selected source < plan.position target.val) ↔ _
    simp only [layerPlacementNextPosition, if_neg chosen]

/-- Adding a fresh layer cannot change any old target's incoming-edge
eligibility, previous-layer relation, forced focus arcs or direct rule. -/
theorem layer_old_incoming_profile_preserved (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (unplaced : ∀ v, selected v → plan.position v = 0)
    (ready : LayerNextFocusReady plan selected) (target : LayerPlacedNode plan) :
    layerPrefixProfile (layerPrefixNextPlan plan selected unplaced ready)
      (layerPrefixOldTarget plan selected unplaced ready target) = layerPrefixProfile plan target := by
  apply layer_incoming_profile_ext
  · rfl
  · funext c
    apply propext
    change (0 < (layerPrefixNextPlan plan selected unplaced ready).position (.inl c) ∧
      (layerPrefixNextPlan plan selected unplaced ready).position (.inl c) + 1 =
        (layerPrefixNextPlan plan selected unplaced ready).position target.val) ↔ _
    rw [layer_prefix_next_placed_position plan selected unplaced ready target.val target.property]
    exact layer_old_target_previous_iff plan selected unplaced ready (.inl c) target
  · funext f
    apply propext
    change (0 < (layerPrefixNextPlan plan selected unplaced ready).position (.inr f) ∧
      (layerPrefixNextPlan plan selected unplaced ready).position (.inr f) + 1 =
        (layerPrefixNextPlan plan selected unplaced ready).position target.val) ↔ _
    rw [layer_prefix_next_placed_position plan selected unplaced ready target.val target.property]
    exact layer_old_target_previous_iff plan selected unplaced ready (.inr f) target
  · funext f
    apply propext
    change (0 < (layerPrefixNextPlan plan selected unplaced ready).position (.inr f) ∧
      (layerPrefixNextPlan plan selected unplaced ready).position (.inr f) <
        (layerPrefixNextPlan plan selected unplaced ready).position target.val ∧ plan.ret ≠ some f) ↔
          (0 < plan.position (.inr f) ∧ plan.position (.inr f) < plan.position target.val ∧ plan.ret ≠ some f)
    rw [layer_prefix_next_placed_position plan selected unplaced ready target.val target.property]
    constructor
    · rintro ⟨active, earlier, ordinary⟩
      have old := (layer_old_target_earlier_iff plan selected unplaced ready (.inr f) target).mp ⟨active, earlier⟩
      exact ⟨old.1, old.2, ordinary⟩
    · rintro ⟨active, earlier, ordinary⟩
      have new := (layer_old_target_earlier_iff plan selected unplaced ready (.inr f) target).mpr ⟨active, earlier⟩
      exact ⟨new.1, new.2, ordinary⟩
  · change decide ((layerPrefixNextPlan plan selected unplaced ready).position target.val = 1) =
      decide (plan.position target.val = 1)
    rw [layer_prefix_next_placed_position plan selected unplaced ready target.val target.property]

end ReducibleFlow.Formal

