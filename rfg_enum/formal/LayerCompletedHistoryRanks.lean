module
public import LayerFutureHistoryInjectivity

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w}

open Classical

noncomputable def layerCompletedHistoryGraph (completed : LayerCompletedHistory C F) :
    {graph : LayerPrefixGraphFamily completed.plan // LayerPrefixGraphGood completed.plan graph.val} :=
  (layerPrefixGoodConfigurationGraphLabels completed.plan).forward completed.history

theorem layer_completed_history_graph_data (completed : LayerCompletedHistory C F) :
    fullPrefixAssemblyData completed.plan completed.placed (layerCompletedHistoryGraph completed).val =
      layerCompletedHistoryData completed := rfl

theorem layer_completed_history_data_acyclic (completed : LayerCompletedHistory C F) :
    Acyclic (levelFedRelation (layerCompletedHistoryData completed)) :=
  full_prefix_assembly_acyclic completed.plan completed.placed (layerCompletedHistoryGraph completed).val

/-- The rank of each completed vertex is determined by its graph alone. -/
theorem layer_completed_history_position_from_data (cones : FiniteListing C) (frees : FiniteListing F)
    (completed : LayerCompletedHistory C F) (node : Sum C F) :
    DAGDepth (optionListing (sumListing cones frees)) (layer_completed_history_data_acyclic completed)
      (some node) = completed.plan.position node := by
  let allowed : C → Prop := fun _ => True
  have portals : ∀ c, ¬ allowed c → ∃ a, completed.plan.focus a = some c :=
    fun _ denied => False.elim (denied True.intro)
  have rank := full_prefix_assembly_canonical_position cones frees completed.plan completed.placed
    (layerCompletedHistoryGraph completed).val (layerCompletedHistoryGraph completed).property allowed portals node
  exact rank

theorem dag_depth_same_relation {V : Type q} (vertices : FiniteListing V)
    (first second : V → V → Prop) (firstAcyclic : Acyclic first) (secondAcyclic : Acyclic second)
    (same : first = second) : DAGDepth vertices firstAcyclic = DAGDepth vertices secondAcyclic := by
  subst second
  rfl

theorem layer_completed_history_same_data_positions (cones : FiniteListing C) (frees : FiniteListing F)
    (first second : LayerCompletedHistory C F)
    (same : layerCompletedHistoryData first = layerCompletedHistoryData second) :
    first.plan.position = second.plan.position := by
  have ranks := dag_depth_same_relation (optionListing (sumListing cones frees))
    (levelFedRelation (layerCompletedHistoryData first)) (levelFedRelation (layerCompletedHistoryData second))
    (layer_completed_history_data_acyclic first) (layer_completed_history_data_acyclic second)
    (congrArg levelFedRelation same)
  funext node
  have equal := congrFun ranks (some node)
  rw [layer_completed_history_position_from_data, layer_completed_history_position_from_data] at equal
  exact equal

theorem layer_future_completed_last_rank (layers : Nat) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) (path : LayerFuturePath plan (layers + 1)) :
    ∃ node, (layerFutureCompleteHistory (layers + 1) plan history path).plan.position node =
      (layerFutureCompleteHistory (layers + 1) plan history path).plan.depth := by
  induction layers generalizing plan with
  | zero =>
    obtain ⟨node, chosen⟩ := path.fst.property.2.2
    refine ⟨node, ?_⟩
    exact layer_prefix_next_selected_position plan path.fst.val path.fst.property.1 path.fst.property.2.1 node chosen
  | succ layers ih =>
    exact ih (layerSelectionSuccessor plan path.fst)
      (layerExtendPrefixHistory plan path.fst history path.snd.fst) path.snd.snd

/-- From an empty-depth seed, the final actual height equals the number
of nonempty steps, also for the zero-vertex case. -/
theorem layer_future_empty_seed_actual_height (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan)
    (emptyDepth : plan.depth = 0) (path : LayerFuturePath plan layers) :
    layerPrefixActualHeight cones frees (layerFutureCompleteHistory layers plan history path).plan = layers := by
  have depth := layer_future_completed_depth layers plan history path
  rw [emptyDepth, Nat.zero_add] at depth
  have upper := layer_prefix_actual_height_depth_bound cones frees
    (layerFutureCompleteHistory layers plan history path).plan
  rw [depth] at upper
  cases layers with
  | zero => omega
  | succ layers =>
    obtain ⟨node, atDepth⟩ := layer_future_completed_last_rank layers plan history path
    have lower := layer_prefix_actual_height_upper cones frees
      (layerFutureCompleteHistory (layers + 1) plan history path).plan node
    rw [atDepth, depth] at lower
    omega

end ReducibleFlow.Formal

