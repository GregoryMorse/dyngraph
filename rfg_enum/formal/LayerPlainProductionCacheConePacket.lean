module
public import LayerPlainProductionCacheConeProfiles
public import RegionCountFormula

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

def layerPlainProductionCacheConeKinds [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) :
    List LayerConePickerKind :=
  (cones.elements.filter chosen).map (layerPlainProductionCacheConeKind cones focus cache)

/-- The literal grouped cone convolution uses only selected cone bits,
the previous cone mask and the externally fixed focus map. -/
def layerPlainProductionCacheConePacket [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (chosen : C → Bool) :
    FiniteWeightedTable LayerConePickerKey :=
  let kinds := layerPlainProductionCacheConeKinds cones focus cache chosen
  layerConePickerGroups (layerConePickerKindCount .plain kinds)
    (layerConePickerKindCount .single kinds) (layerConePickerKindCount .late kinds)

/-- The full kind list, including its multiplicity, is identified with
the actual selected-cone profiles. This is stronger than just agreeing
on the total number of selected cones. -/
theorem layer_plain_cache_cone_kinds_exact [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (selected : LayerNextSelection (layerPlainCountPlan state))
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    ((layerSelectedConePickerListing cones (layerPlainCountPlan state) selected).elements.map
      (fun c => layerConePickerKind (layerSelectedConePickerProfiles (layerPlainCountPlan state) selected c))) =
        layerPlainProductionCacheConeKinds cones state.focus (layerPlainProductionCacheData state) chosen := by
  classical
  have kinds :
      ((layerSelectedConePickerListing cones (layerPlainCountPlan state) selected).elements.map
        (fun c => layerConePickerKind (layerSelectedConePickerProfiles (layerPlainCountPlan state) selected c))) =
      ((layerSelectedConePickerListing cones (layerPlainCountPlan state) selected).elements.map
        (fun c => layerPlainProductionCacheConeKind cones state.focus (layerPlainProductionCacheData state) c.val)) := by
    apply List.map_congr_left
    intro c _
    exact (layer_plain_cache_cone_kind_exact cones state c.val).symm
  rw [kinds]
  have values := congrArg (fun entries : List C =>
    entries.map (layerPlainProductionCacheConeKind cones state.focus (layerPlainProductionCacheData state)))
      (subtype_listing_values cones (fun c => selected.val (.inl c)))
  rw [List.map_map] at values
  simp only [Function.comp_def] at values
  change ((subtypeListing cones (fun c => selected.val (.inl c))).elements.map
    (fun c => layerPlainProductionCacheConeKind cones state.focus (layerPlainProductionCacheData state) c.val)) = _
  rw [values]
  unfold layerPlainProductionCacheConeKinds
  congr 1
  apply congrArg (fun test : C → Bool => cones.elements.filter test)
  funext c
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (selectionMatch c).symm

theorem layer_plain_cache_cone_packet_fold [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) (chosen : C → Bool)
    (observe : LayerConePickerKey → Int) :
    weightedTableObservation (layerConePickerFold (layerPlainProductionCacheConeKinds cones focus cache chosen)) observe =
      weightedTableObservation (layerPlainProductionCacheConePacket cones focus cache chosen) observe :=
  layer_cone_picker_group_counts_exact _ observe

/-- The production packet equals the complete enabled signed assignment
sum for every joint continuation observation, not merely after setting
the continuation to one. -/
theorem layer_plain_cache_cone_packet_observation [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (selected : LayerNextSelection (layerPlainCountPlan state))
    (later : state.depth ≠ 0) (chosen : C → Bool)
    (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c))
    (observe : LayerConePickerKey → Int) :
    ((layerEnabledRegimeAssignmentListing
      (layerSelectedConePickerListing cones (layerPlainCountPlan state) selected)
      (layerSelectedConePickerProfiles (layerPlainCountPlan state) selected)).elements.map (fun regimes =>
        layerRegimeAssignmentSign (layerSelectedConePickerListing cones (layerPlainCountPlan state) selected) regimes.val *
          observe (layerConePickerAssignmentKey
            (layerSelectedConePickerListing cones (layerPlainCountPlan state) selected).elements regimes.val))).sum =
      weightedTableObservation (layerPlainProductionCacheConePacket cones state.focus
        (layerPlainProductionCacheData state) chosen) observe := by
  rw [layer_next_selected_cone_picker_product cones (layerPlainCountPlan state) selected later,
    layer_plain_cache_cone_kinds_exact cones state selected chosen selectionMatch]
  exact layer_plain_cache_cone_packet_fold cones state.focus (layerPlainProductionCacheData state) chosen observe

end ReducibleFlow.Formal

