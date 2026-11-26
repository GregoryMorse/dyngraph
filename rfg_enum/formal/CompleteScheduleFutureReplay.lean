module
public import LayerCompleteConfigurationReplay
public import CompleteLayerScheduleBijection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

def layerEmptyPrefixPlan (forest : RootedFocusForest C) (ret : Option F) : LayerPrefixPlan C F where
  focus := forest.val
  acyclic := forest.property
  position := fun _ => 0
  depth := 0
  bounded := fun _ => Nat.le_refl _
  ret := ret
  focusEarlier := fun _ _ _ active => False.elim (Nat.lt_irrefl 0 active)

def layerEmptyPrefixHistory (forest : RootedFocusForest C) (ret : Option F) :
    LayerGoodPrefixConfiguration (layerEmptyPrefixPlan forest ret) :=
  ⟨fun target => False.elim (Nat.lt_irrefl 0 target.property),
    fun target => False.elim (Nat.lt_irrefl 0 target.property)⟩

theorem layer_empty_prefix_history_unique (forest : RootedFocusForest C) (ret : Option F)
    (history : LayerGoodPrefixConfiguration (layerEmptyPrefixPlan forest ret)) :
    history = layerEmptyPrefixHistory forest ret := by
  apply Subtype.ext
  funext target
  exact False.elim (Nat.lt_irrefl 0 target.property)

theorem layer_rank_cut_zero_common_seed (plan : LayerPrefixPlan C F)
    (forest : RootedFocusForest C) (ret : Option F) (focus : plan.focus = forest.val)
    (returnNode : plan.ret = ret) :
    layerPrefixRankCut plan 0 = layerEmptyPrefixPlan forest ret := by
  apply layer_prefix_plan_ext
  · exact focus
  · funext node
    exact layer_rank_cut_zero_position plan node
  · rfl
  · exact returnNode

noncomputable def layerPrefixGoodConfigurationGraphLabels (plan : LayerPrefixPlan C F) :
    LabelIso (LayerGoodPrefixConfiguration plan)
      {graph : LayerPrefixGraphFamily plan // LayerPrefixGraphGood plan graph.val} :=
  (layerGoodOptionalEdgeLabels (layerPrefixProfile plan)).trans (layerGoodPrefixGraphLabels plan)

theorem layer_good_configuration_graph_data_inverse (plan : LayerPrefixPlan C F)
    (placed : ∀ node, 0 < plan.position node)
    (graph : {graph : LayerPrefixGraphFamily plan // LayerPrefixGraphGood plan graph.val}) :
    layerCompleteConfigurationData plan ((layerPrefixGoodConfigurationGraphLabels plan).backward graph) placed =
      fullPrefixAssemblyData plan placed graph.val := by
  rw [layer_complete_configuration_data_graph]
  apply congrArg (fullPrefixAssemblyData plan placed)
  exact congrArg (fun goodGraph => goodGraph.val)
    ((layerPrefixGoodConfigurationGraphLabels plan).right_inverse graph)

noncomputable def layerScheduleConfiguration (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F)
    (schedule : FullLayerSchedule cones frees forest ret) :
    LayerGoodPrefixConfiguration (fullLayerPositionPlan cones frees forest ret schedule.fst) :=
  (layerPrefixGoodConfigurationGraphLabels (fullLayerPositionPlan cones frees forest ret schedule.fst)).backward
    schedule.snd

noncomputable def layerScheduleFutureHeight (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F)
    (schedule : FullLayerSchedule cones frees forest ret) : Nat :=
  layerPrefixActualHeight cones frees (fullLayerPositionPlan cones frees forest ret schedule.fst)

noncomputable def layerScheduleFuture (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F)
    (schedule : FullLayerSchedule cones frees forest ret) :
    LayerFuturePath (layerEmptyPrefixPlan forest ret) (layerScheduleFutureHeight cones frees forest ret schedule) :=
  layerFutureReplan
    (layerPrefixRankCut (fullLayerPositionPlan cones frees forest ret schedule.fst) 0)
    (layerEmptyPrefixPlan forest ret)
    (layer_rank_cut_zero_common_seed (fullLayerPositionPlan cones frees forest ret schedule.fst) forest ret rfl rfl)
    (layerScheduleFutureHeight cones frees forest ret schedule)
    (layerCompleteConfigurationFuture cones frees (fullLayerPositionPlan cones frees forest ret schedule.fst)
      (layerScheduleConfiguration cones frees forest ret schedule)
      (full_layer_position_all_placed cones frees forest ret schedule.fst))

theorem layer_schedule_future_height_bound (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F)
    (schedule : FullLayerSchedule cones frees forest ret) :
    layerScheduleFutureHeight cones frees forest ret schedule ≤ fullLayerDepth cones frees :=
  layer_prefix_actual_height_depth_bound cones frees (fullLayerPositionPlan cones frees forest ret schedule.fst)

/-- Every independently enumerated good schedule is replayed from one
common empty state and gives exactly its original full graph data. -/
theorem layer_schedule_future_graph_data (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F)
    (schedule : FullLayerSchedule cones frees forest ret) :
    layerCompletedHistoryData (layerFutureCompleteHistory (layerScheduleFutureHeight cones frees forest ret schedule)
      (layerEmptyPrefixPlan forest ret) (layerEmptyPrefixHistory forest ret)
      (layerScheduleFuture cones frees forest ret schedule)) =
      fullPrefixAssemblyData (fullLayerPositionPlan cones frees forest ret schedule.fst)
        (full_layer_position_all_placed cones frees forest ret schedule.fst) schedule.snd.val := by
  let plan := fullLayerPositionPlan cones frees forest ret schedule.fst
  let config := layerScheduleConfiguration cones frees forest ret schedule
  let same := layer_rank_cut_zero_common_seed plan forest ret rfl rfl
  have initial := layer_empty_prefix_history_unique forest ret
    (layerGoodHistoryReplan (layerPrefixRankCut plan 0) (layerEmptyPrefixPlan forest ret) same
      (layerRankCutGoodConfiguration plan 0 config))
  unfold layerScheduleFuture layerScheduleFutureHeight
  rw [← initial]
  have replay := layer_future_complete_history_replan (layerPrefixRankCut plan 0)
    (layerEmptyPrefixPlan forest ret) same (layerPrefixActualHeight cones frees plan)
    (layerRankCutGoodConfiguration plan 0 config)
    (layerCompleteConfigurationFuture cones frees plan config
      (full_layer_position_all_placed cones frees forest ret schedule.fst))
  rw [replay, layer_complete_configuration_future_graph_data]
  exact layer_good_configuration_graph_data_inverse plan
    (full_layer_position_all_placed cones frees forest ret schedule.fst) schedule.snd

theorem layer_schedule_future_fixed_focus_assembly (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (schedule : FullLayerSchedule cones frees forest ret) :
    layerCompletedHistoryData (layerFutureCompleteHistory (layerScheduleFutureHeight cones frees forest ret schedule)
      (layerEmptyPrefixPlan forest ret) (layerEmptyPrefixHistory forest ret)
      (layerScheduleFuture cones frees forest ret schedule)) =
      (scheduleToFixedFocusAssembly cones frees forest allowed ret portals schedule).val.val :=
  layer_schedule_future_graph_data cones frees forest ret schedule

end ReducibleFlow.Formal

