module
public import LayerPrefixConfigurationExtension
public import LevelAssemblyDegreeKeys

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_prefix_extension_old_column (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (config : LayerGoodPrefixConfiguration (layerPrefixNextPlan plan selected unplaced ready))
    (target : LayerPlacedNode plan) :
    (((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).fst.val target).val =
      (config.val (layerPrefixOldTarget plan selected unplaced ready target)).val := rfl

theorem layer_prefix_extension_new_column (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (config : LayerGoodPrefixConfiguration (layerPrefixNextPlan plan selected unplaced ready))
    (target : {v : Sum C F // selected v}) :
    (((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).snd.val target).val =
      (config.val (layerPrefixNextTarget plan selected unplaced ready target)).val := rfl

/-- Count any selected column property directly on the actual prefix.
The inverse edge split preserves its full raw neighborhood. -/
theorem layer_prefix_extension_column_selection (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (config : LayerGoodPrefixConfiguration (layerPrefixNextPlan plan selected unplaced ready))
    (test : Sum C F → LayerIncomingBits F → Prop) :
    selectionSize
      (layerPlacedNodeListing cones frees (layerPrefixNextPlan plan selected unplaced ready)).elements
      (fun target => test target.val (config.val target).val) =
      selectionSize (layerPlacedNodeListing cones frees plan).elements
        (fun target => test target.val
          (((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).fst.val target).val) +
      selectionSize (layerNextTargetListing cones frees selected).elements
        (fun target => test target.val
          (((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).snd.val target).val) := by
  let oldTest := fun target : LayerPlacedNode plan => test target.val
    (((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).fst.val target).val
  let freshTest := fun target : {v : Sum C F // selected v} => test target.val
    (((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).snd.val target).val
  let splitTest := Sum.elim oldTest freshTest
  have atMerge : ∀ target, splitTest target =
      test (Sum.elim Subtype.val Subtype.val target)
        (config.val (layerPrefixMergeTarget plan selected unplaced ready target)).val := by
    intro target
    cases target with
    | inl old => rfl
    | inr fresh => rfl
  have marks : ∀ target, splitTest (layerPrefixSplitTarget plan selected unplaced ready target) ↔
      test target.val (config.val target).val := by
    intro target
    have eq := atMerge (layerPrefixSplitTarget plan selected unplaced ready target)
    rw [layer_prefix_split_preserves_node, layer_prefix_target_merge_split] at eq
    exact Iff.of_eq eq
  have count := selection_size_marked_relabel
    (layerPlacedNodeListing cones frees (layerPrefixNextPlan plan selected unplaced ready))
    (sumListing (layerPlacedNodeListing cones frees plan) (layerNextTargetListing cones frees selected))
    (layerPrefixTargetSplitLabels plan selected unplaced ready)
    (fun target => test target.val (config.val target).val) splitTest marks
  exact count.trans (selection_size_marked_sum
    (layerPlacedNodeListing cones frees plan) (layerNextTargetListing cones frees selected) oldTest freshTest)

theorem layer_prefix_extension_direct_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (config : LayerGoodPrefixConfiguration (layerPrefixNextPlan plan selected unplaced ready)) :
    selectionSize
      (layerPlacedNodeListing cones frees (layerPrefixNextPlan plan selected unplaced ready)).elements
      (fun target => (config.val target).val.direct = true) =
      selectionSize (layerPlacedNodeListing cones frees plan).elements
        (fun target => (((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).fst.val target).val.direct = true) +
      selectionSize (layerNextTargetListing cones frees selected).elements
        (fun target => (((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).snd.val target).val.direct = true) :=
  layer_prefix_extension_column_selection cones frees plan selected unplaced ready config (fun _ bits => bits.direct = true)

theorem layer_prefix_extension_nonreturn_degree (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (config : LayerGoodPrefixConfiguration (layerPrefixNextPlan plan selected unplaced ready)) (f : F) :
    selectionSize
      (layerPlacedNodeListing cones frees (layerPrefixNextPlan plan selected unplaced ready)).elements
      (fun target => LevelPhysicalNode plan.ret target.val ∧ (config.val target).val.freeSources f) =
      selectionSize (layerPlacedNodeListing cones frees plan).elements
        (fun target => LevelPhysicalNode plan.ret target.val ∧
          (((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).fst.val target).val.freeSources f) +
      selectionSize (layerNextTargetListing cones frees selected).elements
        (fun target => LevelPhysicalNode plan.ret target.val ∧
          (((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).snd.val target).val.freeSources f) :=
  layer_prefix_extension_column_selection cones frees plan selected unplaced ready config
    (fun target bits => LevelPhysicalNode plan.ret target ∧ bits.freeSources f)

/-- The same actual split applies to each source's contribution to the
return target. This is separate from its non-return degree class. -/
theorem layer_prefix_extension_return_shot_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (config : LayerGoodPrefixConfiguration (layerPrefixNextPlan plan selected unplaced ready)) (f r : F) :
    selectionSize
      (layerPlacedNodeListing cones frees (layerPrefixNextPlan plan selected unplaced ready)).elements
      (fun target => target.val = .inr r ∧ (config.val target).val.freeSources f) =
      selectionSize (layerPlacedNodeListing cones frees plan).elements
        (fun target => target.val = .inr r ∧
          (((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).fst.val target).val.freeSources f) +
      selectionSize (layerNextTargetListing cones frees selected).elements
        (fun target => target.val = .inr r ∧
          (((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).snd.val target).val.freeSources f) :=
  layer_prefix_extension_column_selection cones frees plan selected unplaced ready config
    (fun target bits => target = .inr r ∧ bits.freeSources f)

theorem layer_prefix_extension_return_direct_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (config : LayerGoodPrefixConfiguration (layerPrefixNextPlan plan selected unplaced ready)) (r : F) :
    selectionSize
      (layerPlacedNodeListing cones frees (layerPrefixNextPlan plan selected unplaced ready)).elements
      (fun target => target.val = .inr r ∧ (config.val target).val.direct = true) =
      selectionSize (layerPlacedNodeListing cones frees plan).elements
        (fun target => target.val = .inr r ∧
          (((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).fst.val target).val.direct = true) +
      selectionSize (layerNextTargetListing cones frees selected).elements
        (fun target => target.val = .inr r ∧
          (((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).snd.val target).val.direct = true) :=
  layer_prefix_extension_column_selection cones frees plan selected unplaced ready config
    (fun target bits => target = .inr r ∧ bits.direct = true)

end ReducibleFlow.Formal


