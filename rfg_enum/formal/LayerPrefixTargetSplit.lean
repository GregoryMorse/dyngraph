module
public import LayerPrefixOldProfile
public import LayerNextSourceRows

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def layerPrefixSplitTarget (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (target : LayerPlacedNode (layerPrefixNextPlan plan selected unplaced ready)) :
    Sum (LayerPlacedNode plan) {v : Sum C F // selected v} :=
  if chosen : selected target.val then .inr ⟨target.val, chosen⟩
  else .inl ⟨target.val, by
    have active := target.property
    change 0 < layerPlacementNextPosition plan.position plan.depth selected target.val at active
    simp only [layerPlacementNextPosition, if_neg chosen] at active
    exact active⟩

def layerPrefixMergeTarget (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected) :
    Sum (LayerPlacedNode plan) {v : Sum C F // selected v} →
      LayerPlacedNode (layerPrefixNextPlan plan selected unplaced ready)
  | .inl target => layerPrefixOldTarget plan selected unplaced ready target
  | .inr target => layerPrefixNextTarget plan selected unplaced ready target

theorem layer_prefix_target_merge_split (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (target : LayerPlacedNode (layerPrefixNextPlan plan selected unplaced ready)) :
    layerPrefixMergeTarget plan selected unplaced ready
      (layerPrefixSplitTarget plan selected unplaced ready target) = target := by
  apply Subtype.ext
  by_cases chosen : selected target.val <;>
    simp [layerPrefixSplitTarget, layerPrefixMergeTarget, layerPrefixOldTarget, layerPrefixNextTarget, chosen]

theorem layer_prefix_target_split_merge (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (target : Sum (LayerPlacedNode plan) {v : Sum C F // selected v}) :
    layerPrefixSplitTarget plan selected unplaced ready
      (layerPrefixMergeTarget plan selected unplaced ready target) = target := by
  cases target with
  | inl old =>
    have notChosen : ¬ selected old.val := fun chosen => by
      have zero := unplaced old.val chosen
      have active := old.property
      omega
    simp [layerPrefixSplitTarget, layerPrefixMergeTarget, layerPrefixOldTarget, notChosen]
  | inr fresh =>
    simp [layerPrefixSplitTarget, layerPrefixMergeTarget, layerPrefixNextTarget, fresh.property]

noncomputable def layerPrefixTargetSplitLabels (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected) :
    LabelIso (LayerPlacedNode (layerPrefixNextPlan plan selected unplaced ready))
      (Sum (LayerPlacedNode plan) {v : Sum C F // selected v}) where
  forward := layerPrefixSplitTarget plan selected unplaced ready
  backward := layerPrefixMergeTarget plan selected unplaced ready
  left_inverse := layer_prefix_target_merge_split plan selected unplaced ready
  right_inverse := layer_prefix_target_split_merge plan selected unplaced ready

theorem layer_prefix_split_preserves_node (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (target : LayerPlacedNode (layerPrefixNextPlan plan selected unplaced ready)) :
    Sum.elim Subtype.val Subtype.val (layerPrefixSplitTarget plan selected unplaced ready target) = target.val := by
  by_cases chosen : selected target.val <;> simp [layerPrefixSplitTarget, chosen]

noncomputable def layerSplitIncomingProfile (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) :
    Sum (LayerPlacedNode plan) {v : Sum C F // selected v} → LayerIncomingProfile C F :=
  Sum.elim (layerPrefixProfile plan) (LayerNextProfiles plan selected)

theorem layer_split_incoming_profile_actual (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (target : Sum (LayerPlacedNode plan) {v : Sum C F // selected v}) :
    layerPrefixProfile (layerPrefixNextPlan plan selected unplaced ready)
      (layerPrefixMergeTarget plan selected unplaced ready target) =
        layerSplitIncomingProfile plan selected target := by
  cases target with
  | inl old => exact layer_old_incoming_profile_preserved plan selected unplaced ready old
  | inr fresh => exact layer_next_incoming_profile_actual plan selected unplaced ready fresh

theorem layer_split_incoming_profile_at_forward (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (target : LayerPlacedNode (layerPrefixNextPlan plan selected unplaced ready)) :
    layerSplitIncomingProfile plan selected (layerPrefixSplitTarget plan selected unplaced ready target) =
      layerPrefixProfile (layerPrefixNextPlan plan selected unplaced ready) target := by
  have transported := layer_split_incoming_profile_actual plan selected unplaced ready
    (layerPrefixSplitTarget plan selected unplaced ready target)
  rw [layer_prefix_target_merge_split] at transported
  exact transported.symm

theorem layer_prefix_next_target_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected) :
    (layerPlacedNodeListing cones frees (layerPrefixNextPlan plan selected unplaced ready)).elements.length =
      (layerPlacedNodeListing cones frees plan).elements.length +
        (layerNextTargetListing cones frees selected).elements.length := by
  let labels := layerPrefixTargetSplitLabels plan selected unplaced ready
  have count := bijection_listing_length
    (layerPlacedNodeListing cones frees (layerPrefixNextPlan plan selected unplaced ready))
    (sumListing (layerPlacedNodeListing cones frees plan) (layerNextTargetListing cones frees selected))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  simpa only [sumListing, List.length_append, List.length_map] using count

end ReducibleFlow.Formal

