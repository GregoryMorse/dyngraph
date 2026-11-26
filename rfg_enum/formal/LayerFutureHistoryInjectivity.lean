module
public import LayerFuturePlacementRecovery

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

def layerCompletedHistoryColumn (completed : LayerCompletedHistory C F) (node : Sum C F) :
    LayerIncomingBits F := (completed.history.val ⟨node, completed.placed node⟩).val

theorem layer_future_completed_old_column (layers : Nat) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) (path : LayerFuturePath plan layers)
    (target : LayerPlacedNode plan) :
    layerCompletedHistoryColumn (layerFutureCompleteHistory layers plan history path) target.val =
      (history.val target).val := by
  induction layers generalizing plan with
  | zero => rfl
  | succ layers ih =>
    let extended := layerExtendPrefixHistory plan path.fst history path.snd.fst
    let carried := layerPrefixOldTarget plan path.fst.val path.fst.property.1 path.fst.property.2.1 target
    have old := ih (layerSelectionSuccessor plan path.fst) extended path.snd.snd carried
    have split := (layerPrefixConfigurationExtensionLabels plan path.fst.val
      path.fst.property.1 path.fst.property.2.1).right_inverse (history, path.snd.fst)
    have column := layer_prefix_extension_old_column plan path.fst.val path.fst.property.1
      path.fst.property.2.1 extended target
    change (((layerPrefixConfigurationExtensionLabels plan path.fst.val
      path.fst.property.1 path.fst.property.2.1).forward
      ((layerPrefixConfigurationExtensionLabels plan path.fst.val
        path.fst.property.1 path.fst.property.2.1).backward (history, path.snd.fst))).fst.val target).val =
        (extended.val carried).val at column
    rw [split] at column
    exact old.trans column.symm

theorem layer_future_completed_fresh_column (layers : Nat) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) (path : LayerFuturePath plan (layers + 1))
    (target : {node : Sum C F // path.fst.val node}) :
    layerCompletedHistoryColumn (layerFutureCompleteHistory (layers + 1) plan history path) target.val =
      (path.snd.fst.val target).val := by
  let extended := layerExtendPrefixHistory plan path.fst history path.snd.fst
  let carried := layerPrefixNextTarget plan path.fst.val path.fst.property.1 path.fst.property.2.1 target
  have old := layer_future_completed_old_column layers (layerSelectionSuccessor plan path.fst)
    extended path.snd.snd carried
  have split := (layerPrefixConfigurationExtensionLabels plan path.fst.val
    path.fst.property.1 path.fst.property.2.1).right_inverse (history, path.snd.fst)
  have column := layer_prefix_extension_new_column plan path.fst.val path.fst.property.1
    path.fst.property.2.1 extended target
  change (((layerPrefixConfigurationExtensionLabels plan path.fst.val
    path.fst.property.1 path.fst.property.2.1).forward
    ((layerPrefixConfigurationExtensionLabels plan path.fst.val
      path.fst.property.1 path.fst.property.2.1).backward (history, path.snd.fst))).snd.val target).val =
      (extended.val carried).val at column
  rw [split] at column
  exact old.trans column.symm

/-- A fixed initial edge history has at most one complete future giving
any specified completed history. First ranks recover the selection;
retained raw columns recover its configuration, then induction recovers
the remaining layers. -/
theorem layer_future_complete_history_injective (layers : Nat) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) :
    Function.Injective (layerFutureCompleteHistory layers plan history) := by
  induction layers generalizing plan with
  | zero =>
    intro first second _
    apply Subtype.ext
    cases first.val
    cases second.val
    rfl
  | succ layers ih =>
    intro first second same
    have selections : first.fst = second.fst := by
      apply Subtype.ext
      funext node
      apply propext
      rw [layer_future_first_selection_iff layers plan history first node,
        layer_future_first_selection_iff layers plan history second node]
      have positions := congrArg (fun completed : LayerCompletedHistory C F => completed.plan.position node) same
      rw [positions]
    rcases first with ⟨selected, config, tail⟩
    rcases second with ⟨otherSelected, otherConfig, otherTail⟩
    dsimp only at selections
    subst otherSelected
    have configurations : config = otherConfig := by
      apply Subtype.ext
      funext target
      apply Subtype.ext
      have columns := congrArg (fun completed : LayerCompletedHistory C F =>
        layerCompletedHistoryColumn completed target.val) same
      have firstColumn := layer_future_completed_fresh_column layers plan history
        (⟨selected, config, tail⟩ : LayerFuturePath plan (layers + 1)) target
      have secondColumn := layer_future_completed_fresh_column layers plan history
        (⟨selected, otherConfig, otherTail⟩ : LayerFuturePath plan (layers + 1)) target
      exact firstColumn.symm.trans (columns.trans secondColumn)
    subst otherConfig
    have tails : tail = otherTail := ih (layerSelectionSuccessor plan selected)
      (layerExtendPrefixHistory plan selected history config) same
    subst otherTail
    rfl

theorem layer_future_equal_history_length (firstLayers secondLayers : Nat) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) (first : LayerFuturePath plan firstLayers)
    (second : LayerFuturePath plan secondLayers)
    (same : layerFutureCompleteHistory firstLayers plan history first =
      layerFutureCompleteHistory secondLayers plan history second) : firstLayers = secondLayers := by
  have depths := congrArg (fun completed : LayerCompletedHistory C F => completed.plan.depth) same
  rw [layer_future_completed_depth, layer_future_completed_depth] at depths
  omega

noncomputable def layerBoundedFutureCompleteHistory (bound : Nat) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) (path : LayerBoundedFuturePath plan bound) :
    LayerCompletedHistory C F := layerFutureCompleteHistory path.fst.val plan history path.snd

theorem layer_bounded_future_complete_history_injective (bound : Nat) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) :
    Function.Injective (layerBoundedFutureCompleteHistory bound plan history) := by
  rintro ⟨firstLength, first⟩ ⟨secondLength, second⟩ same
  have lengths : firstLength = secondLength := Fin.ext
    (layer_future_equal_history_length firstLength.val secondLength.val plan history first second same)
  subst secondLength
  have paths : first = second := layer_future_complete_history_injective firstLength.val plan history same
  subst second
  rfl

end ReducibleFlow.Formal

