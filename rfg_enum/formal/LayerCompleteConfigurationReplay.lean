module
public import LayerRankCutReplay

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def layerPrefixActualHeight (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : Nat :=
  listNatMaximum ((sumListing cones frees).elements.map plan.position)

theorem layer_prefix_actual_height_upper (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (node : Sum C F) :
    plan.position node ≤ layerPrefixActualHeight cones frees plan := by
  apply list_nat_maximum_member
  exact List.mem_map.mpr ⟨node, (sumListing cones frees).complete node, rfl⟩

theorem layer_prefix_actual_height_depth_bound (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : layerPrefixActualHeight cones frees plan ≤ plan.depth := by
  have maxBound : ∀ xs : List Nat, (∀ n, n ∈ xs → n ≤ plan.depth) → listNatMaximum xs ≤ plan.depth := by
    intro xs
    induction xs with
    | nil => intro _; exact Nat.zero_le _
    | cons n xs ih =>
      intro bound
      apply Nat.max_le.mpr
      exact ⟨bound n (List.mem_cons_self ..), ih (fun k member => bound k (List.mem_cons_of_mem n member))⟩
  apply maxBound
  intro n member
  obtain ⟨node, _, equal⟩ := List.mem_map.mp member
  rw [← equal]
  exact plan.bounded node

theorem layer_prefix_actual_height_attained (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (positive : 0 < layerPrefixActualHeight cones frees plan) :
    ∃ node, plan.position node = layerPrefixActualHeight cones frees plan := by
  obtain ⟨node, _, equal⟩ := List.mem_map.mp (list_nat_maximum_positive positive)
  exact ⟨node, equal⟩

theorem layer_complete_actual_ranks_occupied (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (config : LayerGoodPrefixConfiguration plan)
    (rank : Nat) (positive : 0 < rank) (below : rank ≤ layerPrefixActualHeight cones frees plan) :
    ∃ node, plan.position node = rank := by
  have heightPositive : 0 < layerPrefixActualHeight cones frees plan := by omega
  exact layer_complete_configuration_ranks_occupied plan config (layerPrefixActualHeight cones frees plan)
    (layer_prefix_actual_height_attained cones frees plan heightPositive) rank positive below

noncomputable def layerCompleteConfigurationFuture (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (config : LayerGoodPrefixConfiguration plan)
    (placed : ∀ node, 0 < plan.position node) :
    LayerFuturePath (layerPrefixRankCut plan 0) (layerPrefixActualHeight cones frees plan) :=
  layerRankReplay plan config (layerPrefixActualHeight cones frees plan) placed
    (layer_prefix_actual_height_upper cones frees plan)
    (layer_complete_actual_ranks_occupied cones frees plan config)
    (layerPrefixActualHeight cones frees plan) 0 (Nat.zero_add _)

theorem layer_complete_configuration_future_reconstruction
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (config : LayerGoodPrefixConfiguration plan) (placed : ∀ node, 0 < plan.position node) :
    layerFutureCompleteHistory (layerPrefixActualHeight cones frees plan) (layerPrefixRankCut plan 0)
      (layerRankCutGoodConfiguration plan 0 config)
      (layerCompleteConfigurationFuture cones frees plan config placed) =
      (⟨layerPrefixRankCut plan (layerPrefixActualHeight cones frees plan),
        layerRankCutGoodConfiguration plan (layerPrefixActualHeight cones frees plan) config,
        fun node => (layer_rank_cut_active_iff plan (layerPrefixActualHeight cones frees plan) node).mpr
          ⟨placed node, layer_prefix_actual_height_upper cones frees plan node⟩⟩ : LayerCompletedHistory C F) :=
  layer_rank_replay_complete_history plan config (layerPrefixActualHeight cones frees plan) placed
    (layer_prefix_actual_height_upper cones frees plan)
    (layer_complete_actual_ranks_occupied cones frees plan config)
    (layerPrefixActualHeight cones frees plan) 0 (Nat.zero_add _)

theorem layer_complete_configuration_future_length_bound
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (config : LayerGoodPrefixConfiguration plan) (placed : ∀ node, 0 < plan.position node) :
    layerPrefixActualHeight cones frees plan ≤
      layerPlacementRemaining (sumListing cones frees) (layerPrefixRankCut plan 0).position :=
  layer_future_path_length_bound cones frees (layerPrefixActualHeight cones frees plan)
    (layerPrefixRankCut plan 0) (layerCompleteConfigurationFuture cones frees plan config placed)

/-- Literal full graph data extracted directly from the accepted columns. -/
def layerCompleteConfigurationData (plan : LayerPrefixPlan C F)
    (config : LayerGoodPrefixConfiguration plan) (placed : ∀ node, 0 < plan.position node) :
    LevelAssemblyData C F where
  focus := plan.focus
  freeEdges f node := (config.val ⟨node, placed node⟩).val.freeSources f
  direct node := (config.val ⟨node, placed node⟩).val.direct = true

def layerCompletedHistoryData (completed : LayerCompletedHistory C F) : LevelAssemblyData C F :=
  layerCompleteConfigurationData completed.plan completed.history completed.placed

theorem layer_complete_configuration_data_graph (plan : LayerPrefixPlan C F)
    (config : LayerGoodPrefixConfiguration plan) (placed : ∀ node, 0 < plan.position node) :
    layerCompleteConfigurationData plan config placed =
      fullPrefixAssemblyData plan placed
        ((layerPrefixOptionalGraphLabels plan).forward
          ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward config.val)) := rfl

theorem layer_complete_configuration_rank_cut_data (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (config : LayerGoodPrefixConfiguration plan)
    (placed : ∀ node, 0 < plan.position node) :
    layerCompleteConfigurationData (layerPrefixRankCut plan (layerPrefixActualHeight cones frees plan))
      (layerRankCutGoodConfiguration plan (layerPrefixActualHeight cones frees plan) config)
      (fun node => (layer_rank_cut_active_iff plan (layerPrefixActualHeight cones frees plan) node).mpr
        ⟨placed node, layer_prefix_actual_height_upper cones frees plan node⟩) =
      layerCompleteConfigurationData plan config placed := by
  apply level_assembly_data_ext
  · rfl
  · rfl
  · rfl

/-- Complete canonical replay recovers the independently specified graph,
including all direct arcs, free arcs, and the fixed focus map. -/
theorem layer_complete_configuration_future_graph_data
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (config : LayerGoodPrefixConfiguration plan) (placed : ∀ node, 0 < plan.position node) :
    layerCompletedHistoryData (layerFutureCompleteHistory (layerPrefixActualHeight cones frees plan)
      (layerPrefixRankCut plan 0) (layerRankCutGoodConfiguration plan 0 config)
      (layerCompleteConfigurationFuture cones frees plan config placed)) =
      layerCompleteConfigurationData plan config placed := by
  rw [layer_complete_configuration_future_reconstruction]
  exact layer_complete_configuration_rank_cut_data cones frees plan config placed

end ReducibleFlow.Formal

