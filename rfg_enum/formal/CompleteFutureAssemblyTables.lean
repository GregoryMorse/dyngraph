module
public import LayerAssemblyEscapeWeights
public import LayerFutureRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

def layerZeroTrackedValues (F : Type w) : LayerTrackedValues F :=
  ⟨0, 0, fun _ => 0, fun _ => 0⟩

theorem layer_empty_prefix_tracked_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) :
    layerPrefixTrackedValues cones frees (layerEmptyPrefixPlan forest ret)
      (layerEmptyPrefixHistory forest ret) = layerZeroTrackedValues F := by
  have zero : ∀ test : LayerPlacedNode (layerEmptyPrefixPlan forest ret) → Prop,
      selectionSize (layerPlacedNodeListing cones frees (layerEmptyPrefixPlan forest ret)).elements test = 0 := by
    intro test
    apply (selection_size_zero_iff_absent _ _).mpr
    intro node _
    exact Nat.lt_irrefl 0 node.property
  apply layer_tracked_values_ext
  · exact zero _
  · cases ret <;> first | rfl | exact zero _
  · funext f
    exact zero _
  · funext f
    cases ret <;> first | rfl | exact zero _

theorem layer_empty_future_assembly_values (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (path : LayerCompleteEmptyFuture cones frees forest ret) :
    layerFutureAccumulate cones frees path.fst.val (layerEmptyPrefixPlan forest ret)
      (layerZeroTrackedValues F) path.snd =
      layerAssemblyTrackedValues cones frees
        (layerEmptyFutureToAssembly cones frees forest allowed ret portals path).val.val ret := by
  have values := layer_future_accumulated_assembly_values cones frees path.fst.val
    (layerEmptyPrefixPlan forest ret) (layerEmptyPrefixHistory forest ret) path.snd
  rw [layer_empty_prefix_tracked_zero] at values
  rw [layer_future_completed_return] at values
  exact values

noncomputable def fixedFocusAssemblyPlainWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (assembly : FixedFocusLevelAssembly forest allowed ret) : Int :=
  if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
    (levelPlainTerminalWeight frees assembly.val.val ret : Int) else 0

noncomputable def fixedFocusAssemblyPlainTable (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (key : Nat × Nat × Bool) : Int :=
  ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map
    (fixedFocusAssemblyPlainWeight cones frees forest allowed ret key)).sum

noncomputable def fixedFocusAssemblyFullRefinedWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (assembly : FixedFocusLevelAssembly forest allowed ret) : Int :=
  if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
    levelAssemblyFullRefinedWeight cones frees assembly.val.val ret histogram else 0

noncomputable def fixedFocusAssemblyFullRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map
    (fixedFocusAssemblyFullRefinedWeight cones frees forest allowed ret key histogram)).sum

noncomputable def fixedFocusAssemblyPhysicalRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map (fun assembly =>
    if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
      levelAssemblyPhysicalRefinedWeight cones frees assembly.val.val ret histogram else 0)).sum

theorem layer_empty_future_plain_path_assembly_weight (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (key : Nat × Nat × Bool) (path : LayerCompleteEmptyFuture cones frees forest ret) :
    layerFuturePlainPathWeight cones frees path.fst.val (layerEmptyPrefixPlan forest ret)
      (layerZeroTrackedValues F) key path.snd =
      fixedFocusAssemblyPlainWeight cones frees forest allowed ret key
        (layerEmptyFutureToAssembly cones frees forest allowed ret portals path) := by
  unfold layerFuturePlainPathWeight
  dsimp only
  rw [layer_empty_future_assembly_values cones frees forest allowed ret portals path,
    layer_assembly_tracked_plain_key, layer_assembly_tracked_plain_terminal]
  rfl

theorem layer_empty_future_refined_path_assembly_weight (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (path : LayerCompleteEmptyFuture cones frees forest ret) :
    layerFutureRefinedPathWeight cones frees path.fst.val (layerEmptyPrefixPlan forest ret)
      (layerZeroTrackedValues F) key histogram path.snd =
      fixedFocusAssemblyFullRefinedWeight cones frees forest allowed ret key histogram
        (layerEmptyFutureToAssembly cones frees forest allowed ret portals path) := by
  unfold layerFutureRefinedPathWeight
  dsimp only
  rw [layer_empty_future_assembly_values cones frees forest allowed ret portals path,
    layer_assembly_tracked_plain_key, layer_assembly_tracked_refined_terminal]
  rfl

/-- This counts the whole independent assembly family, not just one
history or one chosen canonical schedule. -/
theorem layer_complete_future_plain_assembly_table (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c) (key : Nat × Nat × Bool) :
    layerFuturePlainBoundedTable cones frees (fullLayerDepth cones frees)
      (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F) key =
      fixedFocusAssemblyPlainTable cones frees forest allowed ret key := by
  have sumIdentity := weighted_sigma_sum_integer (finListing (fullLayerDepth cones frees + 1))
    (fun layers => layerFuturePathListing cones frees (layerEmptyPrefixPlan forest ret) layers.val)
    (fun path => layerFuturePlainPathWeight cones frees path.fst.val (layerEmptyPrefixPlan forest ret)
      (layerZeroTrackedValues F) key path.snd)
  change ((layerCompleteEmptyFutureListing cones frees forest ret).elements.map _).sum =
    layerFuturePlainBoundedTable cones frees (fullLayerDepth cones frees)
      (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F) key at sumIdentity
  rw [← sumIdentity]
  apply weighted_sum_relabel_integer _ _ (layerCompleteFutureAssemblyLabels cones frees forest allowed ret portals)
  exact layer_empty_future_plain_path_assembly_weight cones frees forest allowed ret portals key

theorem layer_complete_future_full_refined_assembly_table (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedBoundedTable cones frees (fullLayerDepth cones frees)
      (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F) key histogram =
      fixedFocusAssemblyFullRefinedTable cones frees forest allowed ret key histogram := by
  have sumIdentity := weighted_sigma_sum_integer (finListing (fullLayerDepth cones frees + 1))
    (fun layers => layerFuturePathListing cones frees (layerEmptyPrefixPlan forest ret) layers.val)
    (fun path => layerFutureRefinedPathWeight cones frees path.fst.val (layerEmptyPrefixPlan forest ret)
      (layerZeroTrackedValues F) key histogram path.snd)
  change ((layerCompleteEmptyFutureListing cones frees forest ret).elements.map _).sum =
    layerFutureRefinedBoundedTable cones frees (fullLayerDepth cones frees)
      (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F) key histogram at sumIdentity
  rw [← sumIdentity]
  apply weighted_sum_relabel_integer _ _ (layerCompleteFutureAssemblyLabels cones frees forest allowed ret portals)
  exact layer_empty_future_refined_path_assembly_weight cones frees forest allowed ret portals key histogram

theorem fixed_focus_refined_table_return_projection (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    fixedFocusAssemblyFullRefinedTable cones frees forest allowed ret key
      (fun tag => histogram tag + levelReturnHistogram ret tag) =
      fixedFocusAssemblyPhysicalRefinedTable cones frees forest allowed ret key histogram := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  unfold fixedFocusAssemblyFullRefinedWeight
  rw [level_assembly_refined_weight_return_projection cones frees allowed ret assembly.val]

theorem layer_complete_future_physical_refined_assembly_table (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedBoundedTable cones frees (fullLayerDepth cones frees)
      (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F) key
      (fun tag => histogram tag + levelReturnHistogram ret tag) =
      fixedFocusAssemblyPhysicalRefinedTable cones frees forest allowed ret key histogram := by
  rw [layer_complete_future_full_refined_assembly_table cones frees forest allowed ret portals,
    fixed_focus_refined_table_return_projection]

end ReducibleFlow.Formal

