module
public import LayerPlainProductionCacheTerminalOutput
public import LayerNextBoundaryTransfer

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_plain_selected_return_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    layerNextReturnRowCount cones frees plan selected (fun _ => True) =
      bitValue (layerSelectionReturnBit plan selected.val) := by
  have count := layer_next_return_picker_count cones frees plan selected
    (fun _ => LayerIncomingRegime.first) (fun _ => True)
  have marker : layerPlainReturnPicker plan selected.val (fun _ => LayerIncomingRegime.first) (fun _ => True) =
      layerSelectionReturnBit plan selected.val := by
    apply Bool.eq_iff_iff.mpr
    simp [layerPlainReturnPicker, layerSelectionReturnBit]
  rw [marker] at count
  exact count

theorem layer_plain_root_only_direct (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F) :
    (layerRawTrackedNext cones frees plan selected (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) old).direct =
      old.direct + (layerNextTargetListing cones frees selected.val).elements.length := by
  simp [layerRawTrackedNext, layerRootOnlyConfiguration, selectionSize]

theorem layer_plain_root_only_return_direct (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F) :
    (layerRawTrackedNext cones frees plan selected (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) old).returnDirect =
      old.returnDirect + bitValue (layerSelectionReturnBit plan selected.val) := by
  have count := layer_plain_selected_return_count cones frees plan selected
  change old.returnDirect +
    (match plan.ret with
    | none => 0
    | some r => selectionSize (layerNextTargetListing cones frees selected.val).elements
        (fun target => target.val = .inr r ∧ true = true)) = _
  simp only [and_true] at ⊢
  unfold layerNextReturnRowCount at count
  simp only [and_true] at count
  cases named : plan.ret <;> simp only [named] at count ⊢ <;>
    exact congrArg (fun n => old.returnDirect + n) count

theorem layer_plain_root_only_degree (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F) (f : F) :
    (layerRawTrackedNext cones frees plan selected (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) old).degree f =
      old.degree f := by
  simp [layerRawTrackedNext, layerRootOnlyConfiguration, selectionSize]

theorem layer_plain_root_only_return_shots (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F) (f : F) :
    (layerRawTrackedNext cones frees plan selected (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) old).returnShots f =
      old.returnShots f := by
  cases named : plan.ret <;> simp [layerRawTrackedNext, layerRootOnlyConfiguration, selectionSize, named]

/-- The first-layer scalar transition consists of one literal root-only
configuration. No signed regime or source multiplicity remains. -/
theorem layer_plain_initial_signed_root_step (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (first : plan.depth = 0) (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones frees layers plan selected old key =
      layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerRawTrackedNext cones frees plan selected (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) old) key := by
  unfold layerFuturePlainSignedStep
  rw [layer_next_signed_rows_sum_good]
  exact layer_next_first_weighted_sum cones frees plan selected.val selected.property.1
    selected.property.2.1 first (fun config =>
      layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerRawTrackedNext cones frees plan selected config old) key)

theorem layer_plain_count_initial_positions_zero (state : LayerPlainCountState C)
    (first : state.depth = 0) (node : Sum C (LayerPlainCountFree state)) :
    (layerPlainCountPlan state).position node = 0 := by
  have bound := (layerPlainCountPlan state).bounded node
  change (layerPlainCountPlan state).position node ≤ state.depth at bound
  omega

theorem layer_plain_count_initial_degree_zero (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) (first : state.depth = 0)
    (f : LayerPlainCountFree state) : (layerPlainCountValues state).degree f = 0 :=
  (layer_plain_count_guard_idle_invariant state guard f (Or.inl (layer_plain_count_initial_positions_zero state first (.inr f)))).1

/-- Initial tracked counters have the two numeric root increments and
no physical degree or return-shot increment. -/
theorem layer_plain_initial_root_values (cones : FiniteListing C) (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) (first : state.depth = 0)
    (selected : LayerNextSelection (layerPlainCountPlan state)) :
    let value := layerRawTrackedNext cones (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected
      (layerRootOnlyConfiguration (LayerNextProfiles (layerPlainCountPlan state) selected.val)) (layerPlainCountValues state)
    value.direct = (layerNextTargetListing cones (layerPlainCountFreeListing state) selected.val).elements.length ∧
      value.returnDirect = bitValue (layerSelectionReturnBit (layerPlainCountPlan state) selected.val) ∧
      (∀ f, value.degree f = 0) ∧ (∀ f, value.returnShots f = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [layer_plain_root_only_direct]
    exact Nat.zero_add _
  · rw [layer_plain_root_only_return_direct]
    exact Nat.zero_add _
  · intro f
    rw [layer_plain_root_only_degree, layer_plain_count_initial_degree_zero state guard first f]
  · intro f
    rw [layer_plain_root_only_return_shots]
    rfl

end ReducibleFlow.Formal

