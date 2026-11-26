module
public import LayerPlainFreshPacketBranch
public import LayerNextRegimeSplit

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def layerSelectedReturnPickerProfiles (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (r : LayerSelectedReturnVertex plan selected) :
    LayerIncomingProfile C F :=
  LayerNextProfiles plan selected.val ⟨.inr r.val, r.property.1⟩

abbrev LayerSelectedConeRegimes (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :=
  {regimes : {c : C // selected.val (.inl c)} → LayerIncomingRegime //
    LayerRegimeAssignmentEnabled (layerSelectedConePickerProfiles plan selected) regimes}

abbrev LayerSelectedReturnRegimes (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :=
  {regimes : LayerSelectedReturnVertex plan selected → LayerIncomingRegime //
    LayerRegimeAssignmentEnabled (layerSelectedReturnPickerProfiles plan selected) regimes}

noncomputable def layerNonFreshPacketAssemble (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (pair : LayerSelectedConeRegimes plan selected × LayerSelectedReturnRegimes plan selected) :
    LayerNonFreshEnabledAssignment plan selected
  | ⟨⟨.inl c, chosen⟩, _⟩ =>
      ⟨pair.fst.val ⟨c, chosen⟩, pair.fst.property ⟨c, chosen⟩⟩
  | ⟨⟨.inr r, chosen⟩, named⟩ =>
      ⟨pair.snd.val ⟨r, chosen, named⟩, pair.snd.property ⟨r, chosen, named⟩⟩

noncomputable def layerNonFreshPacketDecode (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (fixed : LayerNonFreshEnabledAssignment plan selected) :
    LayerSelectedConeRegimes plan selected × LayerSelectedReturnRegimes plan selected :=
  (⟨fun c => (fixed ⟨⟨.inl c.val, c.property⟩, True.intro⟩).val,
      fun c => (fixed ⟨⟨.inl c.val, c.property⟩, True.intro⟩).property⟩,
   ⟨fun r => (fixed ⟨⟨.inr r.val, r.property.1⟩, r.property.2⟩).val,
      fun r => (fixed ⟨⟨.inr r.val, r.property.1⟩, r.property.2⟩).property⟩)

theorem layer_non_fresh_packet_decode_assemble (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (pair : LayerSelectedConeRegimes plan selected × LayerSelectedReturnRegimes plan selected) :
    layerNonFreshPacketDecode plan selected (layerNonFreshPacketAssemble plan selected pair) = pair := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · apply Subtype.ext
    rfl

theorem layer_non_fresh_packet_assemble_decode (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (fixed : LayerNonFreshEnabledAssignment plan selected) :
    layerNonFreshPacketAssemble plan selected (layerNonFreshPacketDecode plan selected fixed) = fixed := by
  funext target
  apply Subtype.ext
  rcases target with ⟨⟨node, chosen⟩, retained⟩
  cases node <;> rfl

noncomputable def layerNonFreshPacketLabels (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    LabelIso (LayerSelectedConeRegimes plan selected × LayerSelectedReturnRegimes plan selected)
      (LayerNonFreshEnabledAssignment plan selected) where
  forward := layerNonFreshPacketAssemble plan selected
  backward := layerNonFreshPacketDecode plan selected
  left_inverse := layer_non_fresh_packet_decode_assemble plan selected
  right_inverse := layer_non_fresh_packet_assemble_decode plan selected

theorem layer_non_fresh_packet_base_cone (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (pair : LayerSelectedConeRegimes plan selected × LayerSelectedReturnRegimes plan selected)
    (c : {c : C // selected.val (.inl c)}) :
    layerNonFreshBase plan selected (layerNonFreshPacketAssemble plan selected pair) ⟨.inl c.val, c.property⟩ =
      pair.fst.val c := rfl

theorem layer_non_fresh_packet_base_return (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (pair : LayerSelectedConeRegimes plan selected × LayerSelectedReturnRegimes plan selected)
    (r : LayerSelectedReturnVertex plan selected) :
    layerNonFreshBase plan selected (layerNonFreshPacketAssemble plan selected pair) ⟨.inr r.val, r.property.1⟩ =
      pair.snd.val r := by
  simp only [layerNonFreshBase, dif_pos r.property.2, layerNonFreshPacketAssemble]

/-- Every enabled fixed assignment splits exactly into the independent
physical-cone and virtual-return alphabets, including an empty return. -/
theorem layer_non_fresh_packet_product_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (weight : LayerNonFreshEnabledAssignment plan selected → Int) :
    ((layerNonFreshEnabledAssignmentListing cones frees plan selected).elements.map weight).sum =
      ((layerEnabledRegimeAssignmentListing (layerSelectedConePickerListing cones plan selected)
        (layerSelectedConePickerProfiles plan selected)).elements.map (fun cone =>
          ((layerEnabledRegimeAssignmentListing (layerSelectedReturnListing frees plan selected)
            (layerSelectedReturnPickerProfiles plan selected)).elements.map (fun ret =>
              weight (layerNonFreshPacketAssemble plan selected (cone, ret)))).sum)).sum := by
  have transport := weighted_sum_relabel_integer
    (productListing
      (layerEnabledRegimeAssignmentListing (layerSelectedConePickerListing cones plan selected)
        (layerSelectedConePickerProfiles plan selected))
      (layerEnabledRegimeAssignmentListing (layerSelectedReturnListing frees plan selected)
        (layerSelectedReturnPickerProfiles plan selected)))
    (layerNonFreshEnabledAssignmentListing cones frees plan selected)
    (layerNonFreshPacketLabels plan selected)
    (fun pair => weight (layerNonFreshPacketAssemble plan selected pair)) weight (fun _ => rfl)
  exact transport.symm.trans (weighted_product_sum_integer _ _ _)

end ReducibleFlow.Formal


