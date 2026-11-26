module
public import LayerFutureTerminalKeys
public import LayerFreshSourceClasses

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_tracked_values_ext {first second : LayerTrackedValues F}
    (direct : first.direct = second.direct) (returnDirect : first.returnDirect = second.returnDirect)
    (degree : first.degree = second.degree) (shots : first.returnShots = second.returnShots) : first = second := by
  cases first
  cases second
  cases direct
  cases returnDirect
  cases degree
  cases shots
  rfl

noncomputable def layerPrefixTrackedValues (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan) : LayerTrackedValues F where
  direct := selectionSize (layerPlacedNodeListing cones frees plan).elements
    (fun target => (history.val target).val.direct = true)
  returnDirect := match plan.ret with
    | none => 0
    | some r => selectionSize (layerPlacedNodeListing cones frees plan).elements
        (fun target => target.val = .inr r ∧ (history.val target).val.direct = true)
  degree := layerPrefixFreeDegree cones frees plan history
  returnShots f := match plan.ret with
    | none => 0
    | some r => layerPrefixReturnShotCount cones frees plan history f r

noncomputable def layerExtendPrefixHistory (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (history : LayerGoodPrefixConfiguration plan) (config : LayerGoodNextConfiguration plan selected.val) :
    LayerGoodPrefixConfiguration (layerSelectionSuccessor plan selected) :=
  (layerPrefixConfigurationExtensionLabels plan selected.val selected.property.1 selected.property.2.1).backward
    (history, config)

/-- The tracked update is proved against the actual union of old and
new edge columns, not merely postulated as a key recurrence. -/
theorem layer_prefix_tracked_extension (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (history : LayerGoodPrefixConfiguration plan) (config : LayerGoodNextConfiguration plan selected.val) :
    layerPrefixTrackedValues cones frees (layerSelectionSuccessor plan selected)
      (layerExtendPrefixHistory plan selected history config) =
        layerTrackedNext cones frees plan selected config (layerPrefixTrackedValues cones frees plan history) := by
  let extended := layerExtendPrefixHistory plan selected history config
  have split : (layerPrefixConfigurationExtensionLabels plan selected.val
      selected.property.1 selected.property.2.1).forward extended = (history, config) :=
    (layerPrefixConfigurationExtensionLabels plan selected.val selected.property.1 selected.property.2.1).right_inverse _
  apply layer_tracked_values_ext
  · have count := layer_prefix_extension_direct_count cones frees plan selected.val
      selected.property.1 selected.property.2.1 extended
    rw [split] at count
    exact count
  · have retSame : (layerSelectionSuccessor plan selected).ret = plan.ret := rfl
    change (match (layerSelectionSuccessor plan selected).ret with
      | none => 0
      | some r => selectionSize (layerPlacedNodeListing cones frees (layerSelectionSuccessor plan selected)).elements
          (fun target : LayerPlacedNode (layerSelectionSuccessor plan selected) =>
            target.val = Sum.inr r ∧ (extended.val target).val.direct = true)) = _
    rw [retSame]
    cases ret : plan.ret with
    | none => simp [layerTrackedNext, layerPrefixTrackedValues, layerNextReturnDirectIncrement, ret]
    | some r =>
      have count := layer_prefix_extension_return_direct_count cones frees plan selected.val
        selected.property.1 selected.property.2.1 extended r
      rw [split] at count
      simp only [layerTrackedNext, layerPrefixTrackedValues, layerNextReturnDirectIncrement, ret]
      exact count
  · funext f
    have count := layer_prefix_free_degree_update cones frees plan selected.val
      selected.property.1 selected.property.2.1 extended f
    rw [split] at count
    exact count
  · funext f
    have retSame : (layerSelectionSuccessor plan selected).ret = plan.ret := rfl
    change (match (layerSelectionSuccessor plan selected).ret with
      | none => 0
      | some r => layerPrefixReturnShotCount cones frees (layerSelectionSuccessor plan selected) extended f r) = _
    rw [retSame]
    cases ret : plan.ret with
    | none => simp [layerTrackedNext, layerPrefixTrackedValues, layerNextReturnShotIncrement, ret]
    | some r =>
      have count := layer_prefix_extension_return_shot_count cones frees plan selected.val
        selected.property.1 selected.property.2.1 extended f r
      rw [split] at count
      simp only [layerTrackedNext, layerPrefixTrackedValues, layerNextReturnShotIncrement, ret]
      exact count

structure LayerCompletedHistory (C : Type u) (F : Type w) where
  plan : LayerPrefixPlan C F
  history : LayerGoodPrefixConfiguration plan
  placed : ∀ node, 0 < plan.position node

noncomputable def layerFutureCompleteHistory : (layers : Nat) → (plan : LayerPrefixPlan C F) →
    LayerGoodPrefixConfiguration plan → LayerFuturePath plan layers → LayerCompletedHistory C F
  | 0, plan, history, path => ⟨plan, history, path.property⟩
  | layers + 1, plan, history, path => layerFutureCompleteHistory layers
      (layerSelectionSuccessor plan path.fst) (layerExtendPrefixHistory plan path.fst history path.snd.fst)
      path.snd.snd

/-- Every accumulated future key is the literal key of its completed
edge configuration, for every possible pre-existing good history. -/
theorem layer_future_history_keys_actual (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan)
    (path : LayerFuturePath plan layers) :
    layerPrefixTrackedValues cones frees (layerFutureCompleteHistory layers plan history path).plan
      (layerFutureCompleteHistory layers plan history path).history =
        layerFutureAccumulate cones frees layers plan (layerPrefixTrackedValues cones frees plan history) path := by
  induction layers generalizing plan with
  | zero => rfl
  | succ layers ih =>
    change layerPrefixTrackedValues cones frees
      (layerFutureCompleteHistory layers (layerSelectionSuccessor plan path.fst)
        (layerExtendPrefixHistory plan path.fst history path.snd.fst) path.snd.snd).plan
      (layerFutureCompleteHistory layers (layerSelectionSuccessor plan path.fst)
        (layerExtendPrefixHistory plan path.fst history path.snd.fst) path.snd.snd).history = _
    rw [ih, layer_prefix_tracked_extension]
    rfl

theorem layer_future_history_plain_key_actual (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan)
    (path : LayerFuturePath plan layers) :
    layerTrackedPlainKey frees (layerPrefixTrackedValues cones frees
      (layerFutureCompleteHistory layers plan history path).plan
      (layerFutureCompleteHistory layers plan history path).history) =
        layerTrackedPlainKey frees (layerFutureAccumulate cones frees layers plan
          (layerPrefixTrackedValues cones frees plan history) path) :=
  congrArg (layerTrackedPlainKey frees) (layer_future_history_keys_actual cones frees layers plan history path)

theorem layer_prefix_tracked_unplaced_degree_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan) (f : F)
    (unplaced : plan.position (.inr f) = 0) : (layerPrefixTrackedValues cones frees plan history).degree f = 0 := by
  apply (selection_size_zero_iff_absent _ _).mpr
  intro target chosen
  exact layer_prefix_unplaced_free_no_edge plan history f unplaced target chosen.2

theorem layer_prefix_tracked_previous_degree_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan) (f : F)
    (previous : layerPlacementCohort plan (.inr f) = .previous) :
    (layerPrefixTrackedValues cones frees plan history).degree f = 0 :=
  layer_prefix_newest_free_degree_zero cones frees plan history f
    ((layer_placement_cohort_previous plan (.inr f)).mp previous).2

end ReducibleFlow.Formal

