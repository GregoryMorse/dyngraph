module
public import LayerValuePopulationState
public import LayerFutureSignedRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

def LayerReturnPlaced (plan : LayerPrefixPlan C F) : Prop :=
  ∃ r, plan.ret = some r ∧ 0 < plan.position (.inr r)

def LayerOneShotReturnCount (plan : LayerPrefixPlan C F) (count : Nat) : Prop :=
  count ≤ 1 ∧ (¬ LayerReturnPlaced plan → count = 0)

/-- A literal return-target count, with no column acceptance hypothesis. -/
noncomputable def layerNextReturnRowCount (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (chosen : {v : Sum C F // selected.val v} → Prop) : Nat :=
  match plan.ret with
  | none => 0
  | some r => selectionSize (layerNextTargetListing cones frees selected.val).elements
      (fun target => target.val = .inr r ∧ chosen target)

theorem layer_next_return_row_count_bound (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (chosen : {v : Sum C F // selected.val v} → Prop) :
    layerNextReturnRowCount cones frees plan selected chosen ≤ 1 := by
  unfold layerNextReturnRowCount
  cases plan.ret with
  | none => exact Nat.zero_le _
  | some r =>
    exact layer_unique_selection_bound (layerNextTargetListing cones frees selected.val) _
      (fun a b first second => Subtype.ext (first.1.trans second.1.symm))

theorem layer_return_placed_successor (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (placed : LayerReturnPlaced plan) :
    LayerReturnPlaced (layerSelectionSuccessor plan selected) := by
  obtain ⟨r, named, active⟩ := placed
  refine ⟨r, named, ?_⟩
  change 0 < (layerPrefixNextPlan plan selected.val selected.property.1
    selected.property.2.1).position (.inr r)
  rw [layer_prefix_next_placed_position plan selected.val selected.property.1
    selected.property.2.1 (.inr r) active]
  exact active

theorem layer_next_return_row_count_zero_placed (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (chosen : {v : Sum C F // selected.val v} → Prop) (placed : LayerReturnPlaced plan) :
    layerNextReturnRowCount cones frees plan selected chosen = 0 := by
  obtain ⟨r, named, active⟩ := placed
  unfold layerNextReturnRowCount
  rw [named]
  apply (selection_size_zero_iff_absent _ _).mpr
  intro target hit
  have isSelected : selected.val (.inr r) := hit.1 ▸ target.property
  have zero := selected.property.1 (.inr r) isSelected
  omega

theorem layer_next_return_row_count_zero_before_placement (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (chosen : {v : Sum C F // selected.val v} → Prop)
    (notPlaced : ¬ LayerReturnPlaced (layerSelectionSuccessor plan selected)) :
    layerNextReturnRowCount cones frees plan selected chosen = 0 := by
  unfold layerNextReturnRowCount
  cases named : plan.ret with
  | none => rfl
  | some r =>
    apply (selection_size_zero_iff_absent _ _).mpr
    intro target hit
    have isSelected : selected.val (.inr r) := hit.1 ▸ target.property
    apply notPlaced
    refine ⟨r, named, ?_⟩
    change 0 < (layerPrefixNextPlan plan selected.val selected.property.1
      selected.property.2.1).position (.inr r)
    rw [layer_prefix_next_selected_position plan selected.val selected.property.1
      selected.property.2.1 (.inr r) isSelected]
    omega

theorem layer_one_shot_return_count_next (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (chosen : {v : Sum C F // selected.val v} → Prop) (count : Nat)
    (valid : LayerOneShotReturnCount plan count) :
    LayerOneShotReturnCount (layerSelectionSuccessor plan selected)
      (count + layerNextReturnRowCount cones frees plan selected chosen) := by
  constructor
  · by_cases placed : LayerReturnPlaced plan
    · rw [layer_next_return_row_count_zero_placed cones frees plan selected chosen placed,
        Nat.add_zero]
      exact valid.1
    · rw [valid.2 placed, Nat.zero_add]
      exact layer_next_return_row_count_bound cones frees plan selected chosen
  · intro notPlaced
    have oldNotPlaced : ¬ LayerReturnPlaced plan := fun placed =>
      notPlaced (layer_return_placed_successor plan selected placed)
    rw [valid.2 oldNotPlaced,
      layer_next_return_row_count_zero_before_placement cones frees plan selected chosen notPlaced]

structure LayerReturnCounterInvariant (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) : Prop where
  direct : LayerOneShotReturnCount plan value.returnDirect
  shots : ∀ f, LayerOneShotReturnCount plan (value.returnShots f)

theorem layer_zero_return_counter_invariant (plan : LayerPrefixPlan C F) :
    LayerReturnCounterInvariant plan (layerZeroTrackedValues F) :=
  ⟨⟨Nat.zero_le _, fun _ => rfl⟩, fun _ => ⟨Nat.zero_le _, fun _ => rfl⟩⟩

/-- This holds for every eligible raw column, including branches that
cancel in the signed sieve. It does not use a good-history assumption. -/
theorem layer_raw_return_counter_invariant_next (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (config : LayerIncomingConfiguration (LayerNextProfiles plan selected.val))
    (value : LayerTrackedValues F) (valid : LayerReturnCounterInvariant plan value) :
    LayerReturnCounterInvariant (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected config value) := by
  constructor
  · exact layer_one_shot_return_count_next cones frees plan selected
      (fun target => (config target).val.direct = true) value.returnDirect valid.direct
  · intro f
    exact layer_one_shot_return_count_next cones frees plan selected
      (fun target => (config target).val.freeSources f) (value.returnShots f) (valid.shots f)

/-- Every complete continuation from an invariant raw counter state
retains the one-shot bounds, even without any accepted past history. -/
theorem layer_future_accumulated_return_bounds (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (valid : LayerReturnCounterInvariant plan value) (path : LayerFuturePath plan layers) :
    (layerFutureAccumulate cones frees layers plan value path).returnDirect ≤ 1 ∧
      ∀ f, (layerFutureAccumulate cones frees layers plan value path).returnShots f ≤ 1 := by
  induction layers generalizing plan value with
  | zero => exact ⟨valid.direct.1, fun f => (valid.shots f).1⟩
  | succ layers ih =>
    have nextValid := layer_raw_return_counter_invariant_next cones frees plan path.fst
      path.snd.fst.val value valid
    rw [layer_raw_tracked_next_good] at nextValid
    exact ih (layerSelectionSuccessor plan path.fst)
      (layerTrackedNext cones frees plan path.fst path.snd.fst value) nextValid path.snd.snd

end ReducibleFlow.Formal

