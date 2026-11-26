module
public import LayerPlainProductionInitialRootFields

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

theorem layer_plain_selection_size_split (cones : FiniteListing C) (frees : FiniteListing F)
    (selected : Sum C F → Prop) :
    selectionSize (sumListing cones frees).elements selected =
      selectionSize cones.elements (fun c => selected (.inl c)) +
        selectionSize frees.elements (fun f => selected (.inr f)) := by
  simp only [selectionSize, sumListing, List.filter_append, List.filter_map, List.length_append,
    List.length_map, Function.comp_def]

theorem layer_plain_selected_return_free_count (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    selectionSize frees.elements (fun f => plan.ret = some f ∧ selected.val (.inr f)) =
      bitValue (layerSelectionReturnBit plan selected.val) := by
  refine (selection_size_unique_bit_indicator frees (fun f => plan.ret = some f ∧ selected.val (.inr f))
    (fun a b left right => Option.some.inj (left.1.symm.trans right.1))).trans ?_
  apply congrArg bitValue
  apply Bool.eq_iff_iff.mpr
  simp only [layerSelectionReturnBit, decide_eq_true_eq]

theorem layer_plain_selected_ordinary_free_count (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    selectionSize frees.elements (LayerRegimeFreshAllowed plan selected) =
      layerFreshSelectedCount frees plan selected.val :=
  (layer_regime_fresh_listing_count frees plan selected).symm.trans
    (layer_fresh_selected_count_regime frees plan selected).symm

/-- The return is counted separately from the ordinary fresh label
fiber; treating it as another physical free would give the wrong binomial. -/
theorem layer_plain_selected_free_size (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    selectionSize frees.elements (fun f => selected.val (.inr f)) =
      layerFreshSelectedCount frees plan selected.val +
        bitValue (layerSelectionReturnBit plan selected.val) := by
  have split := selection_size_test_partition frees.elements
    (fun f => selected.val (.inr f)) (fun f => plan.ret = some f)
  have ordinary : (fun f => ¬ plan.ret = some f ∧ selected.val (.inr f)) =
      LayerRegimeFreshAllowed plan selected := by
    funext f
    apply propext
    exact ⟨fun hit => ⟨hit.2, hit.1⟩, fun hit => ⟨hit.2, hit.1⟩⟩
  rw [ordinary, layer_plain_selected_ordinary_free_count, layer_plain_selected_return_free_count] at split
  exact split

theorem layer_plain_chosen_cone_count (cones : FiniteListing C)
    (selected : C → Prop) (chosen : C → Bool) (same : ∀ c, chosen c = true ↔ selected c) :
    selectionSize cones.elements selected = (cones.elements.filter chosen).length := by
  rw [selection_size_computable_filter]
  apply congrArg (fun test : C → Bool => (cones.elements.filter test).length)
  funext c
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (same c).symm

/-- The root direct increment is the literal numeric selection size,
for every mixed cone/free/return boundary case. -/
theorem layer_plain_selected_target_size (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (chosen : C → Bool)
    (same : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    (layerNextTargetListing cones frees selected.val).elements.length =
      (cones.elements.filter chosen).length + layerFreshSelectedCount frees plan selected.val +
        bitValue (layerSelectionReturnBit plan selected.val) := by
  change (subtypeListing (sumListing cones frees) selected.val).elements.length = _
  rw [selection_size_listing, layer_plain_selection_size_split, layer_plain_selected_free_size,
    layer_plain_chosen_cone_count cones _ chosen same]
  exact (Nat.add_assoc _ _ _).symm

theorem layer_plain_selected_target_size_key (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected = layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    (layerNextTargetListing cones frees selected.val).elements.length =
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn := by
  have conesMatch := congrArg (fun key : LayerRawSelectionParameter C => key.fst.fst) keyMatch
  have returnMatch := congrArg (fun key : LayerRawSelectionParameter C => key.fst.snd) keyMatch
  have freshMatch := congrArg (fun key : LayerRawSelectionParameter C => key.snd) keyMatch
  have bits : ∀ c, chosen c = true ↔ selected.val (.inl c) := by
    intro c
    exact (Iff.of_eq (congrFun conesMatch c)).symm
  rw [layer_plain_selected_target_size cones frees plan selected chosen bits]
  change (cones.elements.filter chosen).length + layerFreshSelectedCount frees plan selected.val +
    bitValue (layerSelectionReturnBit plan selected.val) = _
  change layerSelectionReturnBit plan selected.val = pickedReturn at returnMatch
  change layerFreshSelectedCount frees plan selected.val = fresh at freshMatch
  rw [returnMatch, freshMatch]
  cases pickedReturn <;> rfl

end ReducibleFlow.Formal

