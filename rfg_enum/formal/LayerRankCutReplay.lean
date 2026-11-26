module
public import LayerRankCutNext
public import LayerFutureHistoryKeys

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

def layerFutureReplan (first second : LayerPrefixPlan C F) (same : first = second)
    (layers : Nat) (path : LayerFuturePath first layers) : LayerFuturePath second layers :=
  same ▸ path

def layerGoodHistoryReplan (first second : LayerPrefixPlan C F) (same : first = second)
    (history : LayerGoodPrefixConfiguration first) : LayerGoodPrefixConfiguration second :=
  same ▸ history

def layerPlacedTargetReplan (first second : LayerPrefixPlan C F) (same : first = second)
    (target : LayerPlacedNode first) : LayerPlacedNode second := same ▸ target

theorem layer_good_history_replan_column (first second : LayerPrefixPlan C F) (same : first = second)
    (history : LayerGoodPrefixConfiguration first) (target : LayerPlacedNode second) :
    ((layerGoodHistoryReplan first second same history).val target).val =
      (history.val (layerPlacedTargetReplan second first same.symm target)).val := by
  subst second
  rfl

theorem layer_future_complete_history_replan (first second : LayerPrefixPlan C F) (same : first = second)
    (layers : Nat) (history : LayerGoodPrefixConfiguration first) (path : LayerFuturePath first layers) :
    layerFutureCompleteHistory layers second (layerGoodHistoryReplan first second same history)
      (layerFutureReplan first second same layers path) =
        layerFutureCompleteHistory layers first history path := by
  subst second
  rfl

theorem layer_rank_step_configuration_replan (plan : LayerPrefixPlan C F) (cut : Nat)
    (occupied : ∃ node, plan.position node = cut + 1) (config : LayerGoodPrefixConfiguration plan) :
    layerGoodHistoryReplan
      (layerSelectionSuccessor (layerPrefixRankCut plan cut) (layerRankStepSelection plan cut occupied))
      (layerPrefixRankCut plan (cut + 1)) (layer_rank_step_successor plan cut occupied)
      (layerRankStepConfiguration plan cut occupied config) =
        layerRankCutGoodConfiguration plan (cut + 1) config := by
  apply Subtype.ext
  funext target
  apply Subtype.ext
  rw [layer_good_history_replan_column]
  change (config.val (layerRankStepTarget plan cut occupied
    (layerPlacedTargetReplan (layerPrefixRankCut plan (cut + 1))
      (layerSelectionSuccessor (layerPrefixRankCut plan cut) (layerRankStepSelection plan cut occupied))
      (layer_rank_step_successor plan cut occupied).symm target))).val =
    (config.val (layerRankCutTarget plan (cut + 1) target)).val
  have rawTarget : ∀ (first second : LayerPrefixPlan C F) (equal : first = second)
      (node : LayerPlacedNode first), (layerPlacedTargetReplan first second equal node).val = node.val := by
    intro first second equal node
    subst second
    rfl
  have targetEqual : layerRankStepTarget plan cut occupied
      (layerPlacedTargetReplan (layerPrefixRankCut plan (cut + 1))
        (layerSelectionSuccessor (layerPrefixRankCut plan cut) (layerRankStepSelection plan cut occupied))
        (layer_rank_step_successor plan cut occupied).symm target) =
        layerRankCutTarget plan (cut + 1) target := by
    apply Subtype.ext
    change (layerPlacedTargetReplan (layerPrefixRankCut plan (cut + 1))
      (layerSelectionSuccessor (layerPrefixRankCut plan cut) (layerRankStepSelection plan cut occupied))
      (layer_rank_step_successor plan cut occupied).symm target).val = target.val
    exact rawTarget _ _ _ target
  rw [targetEqual]

/-- Replay a complete graph using its occupied canonical ranks. -/
noncomputable def layerRankReplay (plan : LayerPrefixPlan C F)
    (config : LayerGoodPrefixConfiguration plan) (height : Nat)
    (placed : ∀ node, 0 < plan.position node) (upper : ∀ node, plan.position node ≤ height)
    (occupied : ∀ rank, 0 < rank → rank ≤ height → ∃ node, plan.position node = rank) :
    (layers : Nat) → (cut : Nat) → cut + layers = height →
      LayerFuturePath (layerPrefixRankCut plan cut) layers
  | 0, cut, bound => ⟨PUnit.unit, by
      intro node
      apply (layer_rank_cut_active_iff plan cut node).mpr
      exact ⟨placed node, by have high := upper node; omega⟩⟩
  | layers + 1, cut, bound =>
      let nextOccupied := occupied (cut + 1) (by omega) (by omega)
      let selected := layerRankStepSelection plan cut nextOccupied
      let tail := layerRankReplay plan config height placed upper occupied layers (cut + 1) (by omega)
      ⟨selected, layerRankStepFreshConfiguration plan cut nextOccupied config,
        layerFutureReplan (layerPrefixRankCut plan (cut + 1))
          (layerSelectionSuccessor (layerPrefixRankCut plan cut) selected)
          (layer_rank_step_successor plan cut nextOccupied).symm layers tail⟩

/-- Every good, fully placed configuration supplies the occupancy needed
by the canonical replay; no extra reachability hypothesis is imposed. -/
theorem layer_complete_configuration_ranks_occupied (plan : LayerPrefixPlan C F)
    (config : LayerGoodPrefixConfiguration plan) (height : Nat)
    (highest : ∃ node, plan.position node = height) (rank : Nat)
    (positive : 0 < rank) (below : rank ≤ height) :
    ∃ node, plan.position node = rank := by
  obtain ⟨node, top⟩ := highest
  have active : 0 < plan.position node := by omega
  apply layer_good_configuration_no_rank_gaps plan config ⟨node, active⟩ rank positive
  change rank ≤ plan.position node
  omega

theorem layer_rank_replay_complete_history (plan : LayerPrefixPlan C F)
    (config : LayerGoodPrefixConfiguration plan) (height : Nat)
    (placed : ∀ node, 0 < plan.position node) (upper : ∀ node, plan.position node ≤ height)
    (occupied : ∀ rank, 0 < rank → rank ≤ height → ∃ node, plan.position node = rank)
    (layers cut : Nat) (bound : cut + layers = height) :
    layerFutureCompleteHistory layers (layerPrefixRankCut plan cut)
      (layerRankCutGoodConfiguration plan cut config)
      (layerRankReplay plan config height placed upper occupied layers cut bound) =
      (⟨layerPrefixRankCut plan height, layerRankCutGoodConfiguration plan height config,
        fun node => (layer_rank_cut_active_iff plan height node).mpr ⟨placed node, upper node⟩⟩ :
          LayerCompletedHistory C F) := by
  induction layers generalizing cut with
  | zero =>
    have equal : cut = height := by omega
    subst cut
    rfl
  | succ layers ih =>
    let nextOccupied := occupied (cut + 1) (by omega) (by omega)
    let selected := layerRankStepSelection plan cut nextOccupied
    let next := layerSelectionSuccessor (layerPrefixRankCut plan cut) selected
    let tail := layerRankReplay plan config height placed upper occupied layers (cut + 1) (by omega)
    change layerFutureCompleteHistory layers next
      (layerExtendPrefixHistory (layerPrefixRankCut plan cut) selected
        (layerRankCutGoodConfiguration plan cut config)
        (layerRankStepFreshConfiguration plan cut nextOccupied config))
      (layerFutureReplan (layerPrefixRankCut plan (cut + 1)) next
        (layer_rank_step_successor plan cut nextOccupied).symm layers tail) = _
    have extended : layerExtendPrefixHistory (layerPrefixRankCut plan cut) selected
        (layerRankCutGoodConfiguration plan cut config)
        (layerRankStepFreshConfiguration plan cut nextOccupied config) =
        layerRankStepConfiguration plan cut nextOccupied config :=
      layer_rank_step_history_reconstructed plan cut nextOccupied config
    rw [extended]
    have carried := layer_rank_step_configuration_replan plan cut nextOccupied config
    have reverse : layerGoodHistoryReplan (layerPrefixRankCut plan (cut + 1)) next
        (layer_rank_step_successor plan cut nextOccupied).symm
        (layerRankCutGoodConfiguration plan (cut + 1) config) =
        layerRankStepConfiguration plan cut nextOccupied config := by
      rw [← carried]
      have inverse : ∀ (first second : LayerPrefixPlan C F) (equal : first = second)
          (history : LayerGoodPrefixConfiguration first),
          layerGoodHistoryReplan second first equal.symm
            (layerGoodHistoryReplan first second equal history) = history := by
        intro first second equal history
        subst second
        rfl
      exact inverse _ _ _ _
    rw [← reverse, layer_future_complete_history_replan]
    exact ih (cut + 1) (by omega)

end ReducibleFlow.Formal

