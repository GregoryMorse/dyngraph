module
public import CompleteScheduleFutureReplay

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_future_completed_depth (layers : Nat) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) (path : LayerFuturePath plan layers) :
    (layerFutureCompleteHistory layers plan history path).plan.depth = plan.depth + layers := by
  induction layers generalizing plan with
  | zero => rfl
  | succ layers ih =>
    change (layerFutureCompleteHistory layers (layerSelectionSuccessor plan path.fst)
      (layerExtendPrefixHistory plan path.fst history path.snd.fst) path.snd.snd).plan.depth = _
    rw [ih]
    change plan.depth + 1 + layers = plan.depth + (layers + 1)
    omega

theorem layer_future_completed_focus (layers : Nat) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) (path : LayerFuturePath plan layers) :
    (layerFutureCompleteHistory layers plan history path).plan.focus = plan.focus := by
  induction layers generalizing plan with
  | zero => rfl
  | succ layers ih =>
    exact ih (layerSelectionSuccessor plan path.fst)
      (layerExtendPrefixHistory plan path.fst history path.snd.fst) path.snd.snd

theorem layer_future_completed_return (layers : Nat) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) (path : LayerFuturePath plan layers) :
    (layerFutureCompleteHistory layers plan history path).plan.ret = plan.ret := by
  induction layers generalizing plan with
  | zero => rfl
  | succ layers ih =>
    exact ih (layerSelectionSuccessor plan path.fst)
      (layerExtendPrefixHistory plan path.fst history path.snd.fst) path.snd.snd

theorem layer_future_completed_keeps_placed (layers : Nat) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) (path : LayerFuturePath plan layers)
    (node : Sum C F) (active : 0 < plan.position node) :
    (layerFutureCompleteHistory layers plan history path).plan.position node = plan.position node := by
  induction layers generalizing plan with
  | zero => rfl
  | succ layers ih =>
    have kept := layer_prefix_next_placed_position plan path.fst.val path.fst.property.1
      path.fst.property.2.1 node active
    have nextActive : 0 < (layerSelectionSuccessor plan path.fst).position node := by
      change 0 < (layerPrefixNextPlan plan path.fst.val path.fst.property.1 path.fst.property.2.1).position node
      rw [kept]
      exact active
    change (layerFutureCompleteHistory layers (layerSelectionSuccessor plan path.fst)
      (layerExtendPrefixHistory plan path.fst history path.snd.fst) path.snd.snd).plan.position node = _
    rw [ih _ _ _ nextActive]
    exact kept

theorem layer_future_completed_unplaced_later (layers : Nat) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) (path : LayerFuturePath plan layers)
    (node : Sum C F) (unplaced : plan.position node = 0) :
    plan.depth < (layerFutureCompleteHistory layers plan history path).plan.position node := by
  induction layers generalizing plan with
  | zero =>
    have active := path.property node
    rw [unplaced] at active
    exact False.elim (Nat.lt_irrefl 0 active)
  | succ layers ih =>
    by_cases chosen : path.fst.val node
    · have nextRank := layer_prefix_next_selected_position plan path.fst.val path.fst.property.1
        path.fst.property.2.1 node chosen
      have nextActive : 0 < (layerSelectionSuccessor plan path.fst).position node := by
        change 0 < (layerPrefixNextPlan plan path.fst.val path.fst.property.1 path.fst.property.2.1).position node
        rw [nextRank]
        omega
      have kept := layer_future_completed_keeps_placed layers (layerSelectionSuccessor plan path.fst)
        (layerExtendPrefixHistory plan path.fst history path.snd.fst) path.snd.snd node nextActive
      change (layerFutureCompleteHistory layers (layerSelectionSuccessor plan path.fst)
        (layerExtendPrefixHistory plan path.fst history path.snd.fst) path.snd.snd).plan.position node = _ at kept
      have oldRank : (layerSelectionSuccessor plan path.fst).position node = plan.depth + 1 := nextRank
      change plan.depth < (layerFutureCompleteHistory layers (layerSelectionSuccessor plan path.fst)
        (layerExtendPrefixHistory plan path.fst history path.snd.fst) path.snd.snd).plan.position node
      rw [kept, oldRank]
      omega
    · have nextZero : (layerSelectionSuccessor plan path.fst).position node = 0 := by
        change layerPlacementNextPosition plan.position plan.depth path.fst.val node = 0
        simp only [layerPlacementNextPosition, if_neg chosen, unplaced]
      have later := ih (layerSelectionSuccessor plan path.fst)
        (layerExtendPrefixHistory plan path.fst history path.snd.fst) path.snd.snd nextZero
      change plan.depth + 1 < (layerFutureCompleteHistory layers (layerSelectionSuccessor plan path.fst)
        (layerExtendPrefixHistory plan path.fst history path.snd.fst) path.snd.snd).plan.position node at later
      exact Nat.lt_trans (by omega) later

/-- The first chosen layer is recovered from final ranks alone. -/
theorem layer_future_first_selection_iff (layers : Nat) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) (path : LayerFuturePath plan (layers + 1))
    (node : Sum C F) :
    path.fst.val node ↔
      (layerFutureCompleteHistory (layers + 1) plan history path).plan.position node = plan.depth + 1 := by
  constructor
  · intro chosen
    have nextRank := layer_prefix_next_selected_position plan path.fst.val path.fst.property.1
      path.fst.property.2.1 node chosen
    have active : 0 < (layerSelectionSuccessor plan path.fst).position node := by
      change 0 < (layerPrefixNextPlan plan path.fst.val path.fst.property.1 path.fst.property.2.1).position node
      rw [nextRank]
      omega
    exact (layer_future_completed_keeps_placed layers (layerSelectionSuccessor plan path.fst)
      (layerExtendPrefixHistory plan path.fst history path.snd.fst) path.snd.snd node active).trans nextRank
  · intro finalRank
    by_cases chosen : path.fst.val node
    · exact chosen
    · by_cases active : 0 < plan.position node
      · have kept := layer_future_completed_keeps_placed (layers + 1) plan history path node active
        have bound := plan.bounded node
        omega
      · have zero : plan.position node = 0 := by omega
        have nextZero : (layerSelectionSuccessor plan path.fst).position node = 0 := by
          change layerPlacementNextPosition plan.position plan.depth path.fst.val node = 0
          simp only [layerPlacementNextPosition, if_neg chosen, zero]
        have later := layer_future_completed_unplaced_later layers (layerSelectionSuccessor plan path.fst)
          (layerExtendPrefixHistory plan path.fst history path.snd.fst) path.snd.snd node nextZero
        change plan.depth + 1 < (layerFutureCompleteHistory (layers + 1) plan history path).plan.position node at later
        omega

end ReducibleFlow.Formal

