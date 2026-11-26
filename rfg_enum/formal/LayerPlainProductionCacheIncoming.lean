module
public import LayerPlainProductionInitialOutput

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- The selected return listing has exactly the named return bit,
not an independently guessed boundary indicator. -/
theorem layer_plain_selected_return_listing_size (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    (layerSelectedReturnListing frees plan selected).elements.length =
      bitValue (layerSelectionReturnBit plan selected.val) := by
  change (subtypeListing frees (fun f => selected.val (.inr f) ∧ plan.ret = some f)).elements.length = _
  rw [selection_size_listing]
  have predicates : (fun f => selected.val (.inr f) ∧ plan.ret = some f) =
      (fun f => plan.ret = some f ∧ selected.val (.inr f)) :=
    funext (fun _ => propext and_comm)
  rw [predicates]
  exact layer_plain_selected_return_free_count frees plan selected

theorem layer_plain_selected_return_present (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    decide (0 < (layerSelectedReturnListing frees plan selected).elements.length) =
      layerSelectionReturnBit plan selected.val := by
  rw [layer_plain_selected_return_listing_size]
  cases layerSelectionReturnBit plan selected.val <;> rfl

/-- Incoming packets and the fresh four-cell multinomial compiler,
computed solely from the parent cache and numeric selection record.
The continuation is joint in all six summary coordinates. -/
def layerPlainProductionCacheIncoming [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (continuation : LayerPlainRegimeSummary → Int) : Int :=
  let kinds := layerPlainProductionCacheConeKinds cones focus cache chosen
  ((numericPopulationRowListing fresh layerOutgoingCellClasses).elements.map (fun row =>
    (numericSequentialMultinomial fresh (numericPopulationParts fresh layerOutgoingCellClasses row).val : Int) *
      layerNumericPacketTransition
        (layerConePickerKindCount .plain kinds) (layerConePickerKindCount .single kinds)
        (layerConePickerKindCount .late kinds) pickedReturn (fun code => (row.val code).val)
        continuation)).sum

theorem layer_plain_cache_incoming_congr [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (first second : LayerPlainRegimeSummary → Int) (same : ∀ summary, first summary = second summary) :
    layerPlainProductionCacheIncoming cones focus cache chosen fresh pickedReturn first =
      layerPlainProductionCacheIncoming cones focus cache chosen fresh pickedReturn second := by
  rw [funext same]

/-- All incoming labels are eliminated from the original noninitial
signed step. The remaining callback is the verified physical class
continuation, to be replaced by the cache-output compiler separately. -/
theorem layer_plain_noninitial_cache_incoming [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (later : state.depth ≠ 0) (selected : LayerNextSelection (layerPlainCountPlan state))
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) (layers : Nat) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones (layerPlainCountFreeListing state) layers (layerPlainCountPlan state)
      selected (layerPlainCountValues state) key =
      layerPlainProductionCacheIncoming cones state.focus (layerPlainProductionCacheData state)
        chosen fresh pickedReturn (fun summary =>
          layerPlainActiveNumericalContinuation cones (layerPlainCountFreeListing state) layers
            (layerPlainCountPlan state) selected (layerPlainCountValues state) summary key chosen
            (fun c => (Iff.of_eq (congrFun (congrArg (fun parameter : LayerRawSelectionParameter C =>
              parameter.fst.fst) keyMatch) c)).symm)) := by
  have conesMatch := congrArg (fun parameter : LayerRawSelectionParameter C => parameter.fst.fst) keyMatch
  have returnMatch := congrArg (fun parameter : LayerRawSelectionParameter C => parameter.fst.snd) keyMatch
  have freshMatch := congrArg (fun parameter : LayerRawSelectionParameter C => parameter.snd) keyMatch
  dsimp only [layerFreshSelectionKey, layerPlainProductionSelectionKey] at conesMatch returnMatch freshMatch
  have bits : ∀ c, chosen c = true ↔ selected.val (.inl c) :=
    fun c => (Iff.of_eq (congrFun conesMatch c)).symm
  have kinds : layerSelectedConeProfileKinds cones (layerPlainCountPlan state) selected =
      layerPlainProductionCacheConeKinds cones state.focus (layerPlainProductionCacheData state) chosen :=
    layer_plain_cache_cone_kinds_exact cones state selected chosen bits
  rw [layer_fresh_selected_count_regime] at freshMatch
  rw [layer_plain_signed_step_active_compositions cones (layerPlainCountFreeListing state) layers
    (layerPlainCountPlan state) selected later (layerPlainCountValues state)
    (layer_plain_count_guard_idle_invariant state guard) key chosen bits]
  dsimp only [layerPlainProductionCacheIncoming]
  rw [freshMatch, kinds, layer_plain_selected_return_present, returnMatch]

end ReducibleFlow.Formal


