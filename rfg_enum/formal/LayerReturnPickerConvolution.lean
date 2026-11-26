module
public import LayerNonFreshPacketSplit

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- An absent return has one empty packet; a present return has exactly
the signed U0/U1/P0/P1 packets. -/
def layerReturnPickerTable (present : Bool) : FiniteWeightedTable LayerConePickerKey :=
  if present then layerConePickerCells .late else [((0, 0, 0), 1)]

theorem layer_return_picker_table_absent :
    layerReturnPickerTable false = [((0, 0, 0), 1)] := rfl

theorem layer_return_picker_table_present :
    layerReturnPickerTable true =
      [((1, 0, 0), 1), ((1, 0, 1), 1), ((0, 1, 0), -1), ((0, 1, 1), -1)] := rfl

theorem layer_selected_return_listing_bound (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    (layerSelectedReturnListing frees plan selected).elements.length ≤ 1 := by
  have bound := layer_unique_selection_bound (layerSelectedReturnListing frees plan selected)
    (fun _ => True) (fun a b _ _ => layer_selected_return_unique plan selected a b)
  have filtered : (layerSelectedReturnListing frees plan selected).elements.filter (fun _ => true) =
      (layerSelectedReturnListing frees plan selected).elements :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  simpa [selectionSize, filtered] using bound

theorem layer_selected_return_picker_kind (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (_later : plan.depth ≠ 0)
    (r : LayerSelectedReturnVertex plan selected) :
    layerConePickerKind (layerSelectedReturnPickerProfiles plan selected r) = .late := by
  have noForced : ¬ LayerForcedPrevious (layerSelectedReturnPickerProfiles plan selected r) := by
    rintro ⟨c, forced, _⟩
    exact forced
  simp only [layerConePickerKind, if_neg noForced]

theorem layer_return_picker_fold_one (observe : LayerConePickerKey → Int) :
    weightedTableObservation (layerConePickerFold [LayerConePickerKind.late]) observe =
      weightedTableObservation (layerConePickerCells .late) observe := by
  rw [layer_cone_picker_fold_observation]
  rfl

theorem layer_selected_return_fold_table (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (observe : LayerConePickerKey → Int) :
    weightedTableObservation (layerConePickerFold ((layerSelectedReturnListing frees plan selected).elements.map
      (fun r => layerConePickerKind (layerSelectedReturnPickerProfiles plan selected r)))) observe =
      weightedTableObservation
        (layerReturnPickerTable (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length)))
        observe := by
  have kinds : (layerSelectedReturnListing frees plan selected).elements.map
      (fun r => layerConePickerKind (layerSelectedReturnPickerProfiles plan selected r)) =
      List.replicate (layerSelectedReturnListing frees plan selected).elements.length LayerConePickerKind.late := by
    have first := List.map_congr_left
      (l := (layerSelectedReturnListing frees plan selected).elements)
      (fun r _ => layer_selected_return_picker_kind plan selected later r)
    refine first.trans ?_
    exact List.map_const
  rw [kinds]
  have bound := layer_selected_return_listing_bound frees plan selected
  cases size : (layerSelectedReturnListing frees plan selected).elements.length with
  | zero => rfl
  | succ n =>
    have zero : n = 0 := by omega
    subst n
    exact layer_return_picker_fold_one observe

/-- The complete enabled return assignment sum is the literal zero-or-one
return table, not an assumed or chosen boundary code. -/
theorem layer_selected_return_picker_product (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (observe : LayerConePickerKey → Int) :
    ((layerEnabledRegimeAssignmentListing (layerSelectedReturnListing frees plan selected)
      (layerSelectedReturnPickerProfiles plan selected)).elements.map (fun regimes =>
        layerRegimeAssignmentSign (layerSelectedReturnListing frees plan selected) regimes.val *
          observe (layerConePickerAssignmentKey
            (layerSelectedReturnListing frees plan selected).elements regimes.val))).sum =
      weightedTableObservation
        (layerReturnPickerTable (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length))) observe := by
  have product := layer_cone_picker_enabled_product (layerSelectedReturnListing frees plan selected)
    (layerSelectedReturnPickerProfiles plan selected) (by
      intro r
      simp [layerSelectedReturnPickerProfiles, LayerNextProfiles, layerNextIncomingProfile, later]) observe
  exact product.trans (layer_selected_return_fold_table frees plan selected later observe)

noncomputable def layerBaseReturnPacketKey (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime) : LayerConePickerKey :=
  layerConePickerAssignmentKey (layerSelectedReturnListing frees plan selected).elements
    (fun r => base ⟨.inr r.val, r.property.1⟩)

theorem layer_base_return_packet_previous_count (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime) :
    (layerBaseReturnPacketKey frees plan selected base).fst =
      bitValue (layerPlainReturnPicker plan selected.val base layerRegimePreviousOpen) :=
  (layer_cone_picker_assignment_previous (layerSelectedReturnListing frees plan selected).elements
    (fun r => base ⟨.inr r.val, r.property.1⟩)).trans
    (layer_return_packet_indicator frees plan selected base layerRegimePreviousOpen)

theorem layer_base_return_packet_older_count (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime) :
    (layerBaseReturnPacketKey frees plan selected base).fst +
        (layerBaseReturnPacketKey frees plan selected base).snd.fst =
      bitValue (layerPlainReturnPicker plan selected.val base layerRegimeOlderOpen) :=
  (layer_cone_picker_assignment_older (layerSelectedReturnListing frees plan selected).elements
    (fun r => base ⟨.inr r.val, r.property.1⟩)).trans
    (layer_return_packet_indicator frees plan selected base layerRegimeOlderOpen)

theorem layer_base_return_packet_direct (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime) :
    (layerBaseReturnPacketKey frees plan selected base).snd.snd =
      layerSelectedReturnDirectPacket frees plan selected base :=
  layer_cone_picker_assignment_direct (layerSelectedReturnListing frees plan selected).elements
    (fun r => base ⟨.inr r.val, r.property.1⟩)

def layerReturnPacketPrevious (key : LayerConePickerKey) : Bool := decide (0 < key.fst)
def layerReturnPacketOlder (key : LayerConePickerKey) : Bool := decide (0 < key.fst + key.snd.fst)

theorem layer_base_return_packet_previous (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime) :
    layerReturnPacketPrevious (layerBaseReturnPacketKey frees plan selected base) =
      layerPlainReturnPicker plan selected.val base layerRegimePreviousOpen := by
  unfold layerReturnPacketPrevious
  rw [layer_base_return_packet_previous_count]
  cases layerPlainReturnPicker plan selected.val base layerRegimePreviousOpen <;> rfl

theorem layer_base_return_packet_older (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime) :
    layerReturnPacketOlder (layerBaseReturnPacketKey frees plan selected base) =
      layerPlainReturnPicker plan selected.val base layerRegimeOlderOpen := by
  unfold layerReturnPacketOlder
  rw [layer_base_return_packet_older_count]
  cases layerPlainReturnPicker plan selected.val base layerRegimeOlderOpen <;> rfl

end ReducibleFlow.Formal

