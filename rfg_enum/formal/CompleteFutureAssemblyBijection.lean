module
public import LayerFutureGraphDataInjectivity

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_completed_history_data_spec (cones : FiniteListing C) (frees : FiniteListing F)
    (completed : LayerCompletedHistory C F) (allowed : C → Prop)
    (portals : ∀ c, ¬ allowed c → ∃ a, completed.plan.focus a = some c) :
    LevelAssemblySpec (layerCompletedHistoryData completed) allowed completed.plan.ret :=
  (fullPrefixLevelAssembly cones frees completed.plan completed.placed
    (layerCompletedHistoryGraph completed).val (layerCompletedHistoryGraph completed).property allowed portals).property

abbrev LayerCompleteEmptyFuture (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) :=
  LayerBoundedFuturePath (layerEmptyPrefixPlan forest ret) (fullLayerDepth cones frees)

noncomputable def layerCompleteEmptyFutureListing (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) :
    FiniteListing (LayerCompleteEmptyFuture cones frees forest ret) :=
  layerBoundedFuturePathListing cones frees (layerEmptyPrefixPlan forest ret) (fullLayerDepth cones frees)

noncomputable def layerEmptyFutureToAssembly (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (path : LayerCompleteEmptyFuture cones frees forest ret) : FixedFocusLevelAssembly forest allowed ret := by
  let completed := layerBoundedFutureCompleteHistory (fullLayerDepth cones frees)
    (layerEmptyPrefixPlan forest ret) (layerEmptyPrefixHistory forest ret) path
  have focus : completed.plan.focus = forest.val :=
    layer_future_completed_focus path.fst.val (layerEmptyPrefixPlan forest ret)
      (layerEmptyPrefixHistory forest ret) path.snd
  have returnNode : completed.plan.ret = ret :=
    layer_future_completed_return path.fst.val (layerEmptyPrefixPlan forest ret)
      (layerEmptyPrefixHistory forest ret) path.snd
  have actualPortals : ∀ c, ¬ allowed c → ∃ a, completed.plan.focus a = some c := by
    rw [focus]
    exact portals
  have good := layer_completed_history_data_spec cones frees completed allowed actualPortals
  rw [returnNode] at good
  exact ⟨⟨layerCompletedHistoryData completed, good⟩, focus⟩

theorem layer_empty_future_to_assembly_data (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (path : LayerCompleteEmptyFuture cones frees forest ret) :
    (layerEmptyFutureToAssembly cones frees forest allowed ret portals path).val.val =
      layerBoundedFutureGraphData (fullLayerDepth cones frees) (layerEmptyPrefixPlan forest ret)
        (layerEmptyPrefixHistory forest ret) path := rfl

noncomputable def layerScheduleBoundedFuture (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F)
    (schedule : FullLayerSchedule cones frees forest ret) : LayerCompleteEmptyFuture cones frees forest ret :=
  ⟨⟨layerScheduleFutureHeight cones frees forest ret schedule, by
      have bound := layer_schedule_future_height_bound cones frees forest ret schedule
      omega⟩, layerScheduleFuture cones frees forest ret schedule⟩

noncomputable def layerFixedFocusAssemblyToFuture (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (assembly : FixedFocusLevelAssembly forest allowed ret) : LayerCompleteEmptyFuture cones frees forest ret :=
  layerScheduleBoundedFuture cones frees forest ret
    (fixedFocusAssemblyToSchedule cones frees forest allowed ret assembly)

theorem layer_fixed_focus_assembly_future_data (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (assembly : FixedFocusLevelAssembly forest allowed ret) :
    layerBoundedFutureGraphData (fullLayerDepth cones frees) (layerEmptyPrefixPlan forest ret)
      (layerEmptyPrefixHistory forest ret)
      (layerFixedFocusAssemblyToFuture cones frees forest allowed ret assembly) = assembly.val.val := by
  have original := layer_schedule_future_fixed_focus_assembly cones frees forest allowed ret portals
    (fixedFocusAssemblyToSchedule cones frees forest allowed ret assembly)
  rw [fixed_focus_assembly_schedule_inverse cones frees forest allowed ret portals assembly] at original
  exact original

theorem layer_assembly_future_assembly_inverse (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (assembly : FixedFocusLevelAssembly forest allowed ret) :
    layerEmptyFutureToAssembly cones frees forest allowed ret portals
      (layerFixedFocusAssemblyToFuture cones frees forest allowed ret assembly) = assembly := by
  apply Subtype.ext
  apply Subtype.ext
  rw [layer_empty_future_to_assembly_data, layer_fixed_focus_assembly_future_data cones frees forest allowed ret portals]

theorem layer_future_assembly_future_inverse (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (path : LayerCompleteEmptyFuture cones frees forest ret) :
    layerFixedFocusAssemblyToFuture cones frees forest allowed ret
      (layerEmptyFutureToAssembly cones frees forest allowed ret portals path) = path := by
  apply layer_bounded_future_graph_data_injective cones frees (fullLayerDepth cones frees)
    (layerEmptyPrefixPlan forest ret) (layerEmptyPrefixHistory forest ret) rfl
  rw [layer_fixed_focus_assembly_future_data cones frees forest allowed ret portals,
    layer_empty_future_to_assembly_data]

/-- The independent assembly family and complete concrete futures have
literal inverse maps, including arbitrary nonempty layers, raw columns
and the empty-vertex boundary. This settles their counting multiplicity. -/
noncomputable def layerCompleteFutureAssemblyLabels (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c) :
    LabelIso (LayerCompleteEmptyFuture cones frees forest ret) (FixedFocusLevelAssembly forest allowed ret) where
  forward := layerEmptyFutureToAssembly cones frees forest allowed ret portals
  backward := layerFixedFocusAssemblyToFuture cones frees forest allowed ret
  left_inverse := layer_future_assembly_future_inverse cones frees forest allowed ret portals
  right_inverse := layer_assembly_future_assembly_inverse cones frees forest allowed ret portals

theorem layer_complete_future_assembly_count (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c) :
    finiteCardinality ⟨layerCompleteEmptyFutureListing cones frees forest ret⟩ =
      finiteCardinality ⟨fixedFocusLevelAssemblyListing cones frees forest allowed ret⟩ := by
  let labels := layerCompleteFutureAssemblyLabels cones frees forest allowed ret portals
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem layer_complete_future_assembly_weighted_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (weight : FixedFocusLevelAssembly forest allowed ret → Int) :
    ((layerCompleteEmptyFutureListing cones frees forest ret).elements.map (fun path =>
      weight (layerEmptyFutureToAssembly cones frees forest allowed ret portals path))).sum =
      ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ (layerCompleteFutureAssemblyLabels cones frees forest allowed ret portals)
    _ weight (fun _ => rfl)

end ReducibleFlow.Formal

