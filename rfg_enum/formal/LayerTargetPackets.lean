module
public import LayerPlainRegimeSummary
public import BipartiteColumnPolynomialCoefficients

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w} {V : Type q}

open Classical

abbrev LayerSelectedReturnVertex (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :=
  {f : F // selected.val (.inr f) ∧ plan.ret = some f}

abbrev LayerTargetPacketParts (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :=
  Sum {c : C // selected.val (.inl c)}
    (Sum (LayerRegimeFreshVertex plan selected) (LayerSelectedReturnVertex plan selected))

def layerTargetPacketMerge (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    LayerTargetPacketParts plan selected → {node : Sum C F // selected.val node}
  | .inl c => ⟨.inl c.val, c.property⟩
  | .inr (.inl f) => ⟨.inr f.val, f.property.1⟩
  | .inr (.inr r) => ⟨.inr r.val, r.property.1⟩

noncomputable def layerTargetPacketSplit (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    {node : Sum C F // selected.val node} → LayerTargetPacketParts plan selected
  | ⟨.inl c, chosen⟩ => .inl ⟨c, chosen⟩
  | ⟨.inr f, chosen⟩ =>
    if ordinary : plan.ret ≠ some f then .inr (.inl ⟨f, chosen, ordinary⟩)
    else .inr (.inr ⟨f, chosen, Classical.not_not.mp ordinary⟩)

theorem layer_target_packet_merge_split (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (target : {node : Sum C F // selected.val node}) :
    layerTargetPacketMerge plan selected (layerTargetPacketSplit plan selected target) = target := by
  rcases target with ⟨node, chosen⟩
  cases node with
  | inl c => rfl
  | inr f =>
    by_cases ordinary : plan.ret ≠ some f
    all_goals simp only [layerTargetPacketSplit, dif_pos ordinary, dif_neg ordinary, layerTargetPacketMerge]

theorem layer_target_packet_split_merge (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (part : LayerTargetPacketParts plan selected) :
    layerTargetPacketSplit plan selected (layerTargetPacketMerge plan selected part) = part := by
  cases part with
  | inl c => rfl
  | inr free =>
    cases free with
    | inl f => simp only [layerTargetPacketMerge, layerTargetPacketSplit, dif_pos f.property.2]
    | inr r =>
      have named : ¬ plan.ret ≠ some r.val := fun ordinary => ordinary r.property.2
      simp only [layerTargetPacketMerge, layerTargetPacketSplit, dif_neg named]

noncomputable def layerTargetPacketLabels (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    LabelIso (LayerTargetPacketParts plan selected) {node : Sum C F // selected.val node} where
  forward := layerTargetPacketMerge plan selected
  backward := layerTargetPacketSplit plan selected
  left_inverse := layer_target_packet_split_merge plan selected
  right_inverse := layer_target_packet_merge_split plan selected

noncomputable def layerSelectedReturnListing (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) : FiniteListing (LayerSelectedReturnVertex plan selected) :=
  subtypeListing frees (fun f => selected.val (.inr f) ∧ plan.ret = some f)

noncomputable def layerTargetPacketListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    FiniteListing (LayerTargetPacketParts plan selected) :=
  sumListing (layerSelectedConePickerListing cones plan selected)
    (sumListing (layerRegimeFreshListing frees plan selected) (layerSelectedReturnListing frees plan selected))

/-- All selected targets are covered exactly once, without deleting
the return placeholder or identifying ordinary frees with it. -/
theorem layer_target_packet_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (weight : {node : Sum C F // selected.val node} → Nat) :
    ((layerNextTargetListing cones frees selected.val).elements.map weight).sum =
      ((layerSelectedConePickerListing cones plan selected).elements.map
        (fun c => weight ⟨.inl c.val, c.property⟩)).sum +
      (((layerRegimeFreshListing frees plan selected).elements.map
        (fun f => weight ⟨.inr f.val, f.property.1⟩)).sum +
       ((layerSelectedReturnListing frees plan selected).elements.map
        (fun r => weight ⟨.inr r.val, r.property.1⟩)).sum) := by
  have transport := weighted_sum_relabel
    (layerTargetPacketListing cones frees plan selected) (layerNextTargetListing cones frees selected.val)
    (layerTargetPacketLabels plan selected) (fun part => weight (layerTargetPacketMerge plan selected part))
    weight (fun _ => rfl)
  refine transport.symm.trans ?_
  simp only [layerTargetPacketListing, sumListing, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, layerTargetPacketMerge]

/-- The same exact target partition also preserves signed products. -/
theorem layer_target_packet_product_integer (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (weight : {node : Sum C F // selected.val node} → Int) :
    ((layerNextTargetListing cones frees selected.val).elements.map weight).prod =
      ((layerSelectedConePickerListing cones plan selected).elements.map
        (fun c => weight ⟨.inl c.val, c.property⟩)).prod *
      (((layerRegimeFreshListing frees plan selected).elements.map
        (fun f => weight ⟨.inr f.val, f.property.1⟩)).prod *
       ((layerSelectedReturnListing frees plan selected).elements.map
        (fun r => weight ⟨.inr r.val, r.property.1⟩)).prod) := by
  have transport := weighted_product_relabel_integer
    (layerTargetPacketListing cones frees plan selected) (layerNextTargetListing cones frees selected.val)
    (layerTargetPacketLabels plan selected) (fun part => weight (layerTargetPacketMerge plan selected part))
    weight (fun _ => rfl)
  refine transport.symm.trans ?_
  simp only [layerTargetPacketListing, sumListing, List.map_append, List.prod_append, List.map_map,
    Function.comp_def, layerTargetPacketMerge]

theorem selection_size_bit_sum (labels : List V) (selected : V → Prop) :
    selectionSize labels selected = (labels.map (fun v => bitValue (decide (selected v)))).sum := by
  rw [bipartite_selection_degree_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  rw [bit_value_decide]

/-- Physical pickers exclude the return summand, not merely its label. -/
theorem layer_physical_packet_pickers (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (openRegime : LayerIncomingRegime → Prop) :
    layerPlainPhysicalPickers cones frees plan selected.val regimes openRegime =
      ((layerSelectedConePickerListing cones plan selected).elements.map
        (fun c => bitValue (decide (openRegime (regimes ⟨.inl c.val, c.property⟩))))).sum +
      ((layerRegimeFreshListing frees plan selected).elements.map
        (fun f => bitValue (decide (openRegime (regimes ⟨.inr f.val, f.property.1⟩))))).sum := by
  unfold layerPlainPhysicalPickers
  rw [bipartite_selection_degree_sum, layer_target_packet_sum]
  calc
    _ = ((layerSelectedConePickerListing cones plan selected).elements.map
        (fun c => bitValue (decide (openRegime (regimes ⟨.inl c.val, c.property⟩))))).sum +
      (((layerRegimeFreshListing frees plan selected).elements.map
        (fun f => bitValue (decide (openRegime (regimes ⟨.inr f.val, f.property.1⟩))))).sum + 0) := by
        congr 1
        · apply congrArg List.sum
          apply List.map_congr_left
          intro c _
          rw [bit_value_decide]
          simp [LevelPhysicalNode]
        · congr 1
          · apply congrArg List.sum
            apply List.map_congr_left
            intro f _
            rw [bit_value_decide]
            simp [LevelPhysicalNode, f.property.2]
          · calc
              _ = ((layerSelectedReturnListing frees plan selected).elements.map (fun _ => 0)).sum := by
                apply congrArg List.sum
                apply List.map_congr_left
                intro r _
                simp [LevelPhysicalNode, r.property.2]
              _ = 0 := sum_map_zero_weights _
    _ = _ := by rw [Nat.add_zero]

theorem layer_direct_bit_indicator (bit : Bool) : bitValue (decide (bit = true)) = bitValue bit := by
  rw [bit_value_decide]
  cases bit <;> simp [bitValue]

theorem layer_target_packet_direct (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime) :
    selectionSize (layerNextTargetListing cones frees selected.val).elements
      (fun target => layerRegimeDirectBit (regimes target) = true) =
      ((layerSelectedConePickerListing cones plan selected).elements.map
        (fun c => bitValue (layerRegimeDirectBit (regimes ⟨.inl c.val, c.property⟩)))).sum +
      (((layerRegimeFreshListing frees plan selected).elements.map
        (fun f => bitValue (layerRegimeDirectBit (regimes ⟨.inr f.val, f.property.1⟩)))).sum +
       ((layerSelectedReturnListing frees plan selected).elements.map
        (fun r => bitValue (layerRegimeDirectBit (regimes ⟨.inr r.val, r.property.1⟩)))).sum) := by
  rw [selection_size_bit_sum]
  refine Eq.trans ?_ (layer_target_packet_sum cones frees plan selected
    (fun target => bitValue (layerRegimeDirectBit (regimes target))))
  apply congrArg List.sum
  apply List.map_congr_left
  intro target _
  rw [bit_value_decide]
  cases shape : layerRegimeDirectBit (regimes target) <;> simp [bitValue]

end ReducibleFlow.Formal

