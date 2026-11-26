module
public import LayerPrefixExtensionKeys
public import MarkedColumnCoverage

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w} {V : Type q}

open Classical

noncomputable def layerDegreePositiveBit (degree : Nat) : Bool := decide (degree ≠ 0)

theorem layer_degree_positive_bit_add (old fresh : Nat) :
    layerDegreePositiveBit (old + fresh) = (layerDegreePositiveBit old || layerDegreePositiveBit fresh) := by
  by_cases oldZero : old = 0
  · subst old
    simp [layerDegreePositiveBit]
  · simp [layerDegreePositiveBit, oldZero]

theorem layer_degree_positive_bit_selection (vertices : FiniteListing V) (selected : V → Prop) :
    layerDegreePositiveBit (selectionSize vertices.elements selected) = decide (∃ v, selected v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [layerDegreePositiveBit, decide_eq_true_eq]
  constructor
  · intro nonzero
    exact (selection_size_positive_iff_exists vertices selected).mp (by omega)
  · intro witness
    have positive := (selection_size_positive_iff_exists vertices selected).mpr witness
    omega

noncomputable def layerPrefixFreeDegree (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (config : LayerGoodPrefixConfiguration plan) (f : F) : Nat :=
  selectionSize (layerPlacedNodeListing cones frees plan).elements
    (fun target => LevelPhysicalNode plan.ret target.val ∧ (config.val target).val.freeSources f)

noncomputable def layerFreshFreeDegree (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (config : LayerGoodNextConfiguration plan selected) (f : F) : Nat :=
  selectionSize (layerNextTargetListing cones frees selected).elements
    (fun target => LevelPhysicalNode plan.ret target.val ∧ (config.val target).val.freeSources f)

theorem layer_prefix_free_degree_update (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (config : LayerGoodPrefixConfiguration (layerPrefixNextPlan plan selected unplaced ready)) (f : F) :
    layerPrefixFreeDegree cones frees (layerPrefixNextPlan plan selected unplaced ready) config f =
      layerPrefixFreeDegree cones frees plan
        ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).fst f +
      layerFreshFreeDegree cones frees plan selected
        ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).snd f :=
  layer_prefix_extension_nonreturn_degree cones frees plan selected unplaced ready config f

/-- The zero/nonzero class used by the plain DP is the actual old class
OR actual new non-return emission. Return-only shots do not change it. -/
theorem layer_prefix_plain_class_update (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (config : LayerGoodPrefixConfiguration (layerPrefixNextPlan plan selected unplaced ready)) (f : F) :
    layerDegreePositiveBit
      (layerPrefixFreeDegree cones frees (layerPrefixNextPlan plan selected unplaced ready) config f) =
      (layerDegreePositiveBit (layerPrefixFreeDegree cones frees plan
        ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).fst f) ||
       decide (∃ target : {node : Sum C F // selected node}, LevelPhysicalNode plan.ret target.val ∧
         (((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).snd.val target).val.freeSources f)) := by
  rw [layer_prefix_free_degree_update, layer_degree_positive_bit_add]
  unfold layerFreshFreeDegree
  rw [layer_degree_positive_bit_selection]

noncomputable def layerPrefixReturnShotCount (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (config : LayerGoodPrefixConfiguration plan) (f r : F) : Nat :=
  selectionSize (layerPlacedNodeListing cones frees plan).elements
    (fun target => target.val = .inr r ∧ (config.val target).val.freeSources f)

noncomputable def layerFreshReturnShotCount (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (config : LayerGoodNextConfiguration plan selected) (f r : F) : Nat :=
  selectionSize (layerNextTargetListing cones frees selected).elements
    (fun target => target.val = .inr r ∧ (config.val target).val.freeSources f)

theorem layer_prefix_return_shot_update (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (config : LayerGoodPrefixConfiguration (layerPrefixNextPlan plan selected unplaced ready)) (f r : F) :
    layerDegreePositiveBit
      (layerPrefixReturnShotCount cones frees (layerPrefixNextPlan plan selected unplaced ready) config f r) =
      (layerDegreePositiveBit (layerPrefixReturnShotCount cones frees plan
        ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).fst f r) ||
       layerDegreePositiveBit (layerFreshReturnShotCount cones frees plan selected
        ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).snd f r)) := by
  have split := layer_prefix_extension_return_shot_count cones frees plan selected unplaced ready config f r
  change layerPrefixReturnShotCount cones frees (layerPrefixNextPlan plan selected unplaced ready) config f r =
    layerPrefixReturnShotCount cones frees plan
      ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).fst f r +
    layerFreshReturnShotCount cones frees plan selected
      ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).snd f r at split
  rw [split, layer_degree_positive_bit_add]

/-- Refined classes accumulate exactly the new physical outdegree while
retaining the separately tracked return bit. This is a literal edge-key
identity, not a declared transition weight. -/
theorem layer_prefix_refined_class_update (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (config : LayerGoodPrefixConfiguration (layerPrefixNextPlan plan selected unplaced ready)) (f r : F) :
    (layerPrefixFreeDegree cones frees (layerPrefixNextPlan plan selected unplaced ready) config f,
      layerDegreePositiveBit (layerPrefixReturnShotCount cones frees
        (layerPrefixNextPlan plan selected unplaced ready) config f r)) =
    (layerPrefixFreeDegree cones frees plan
      ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).fst f +
      layerFreshFreeDegree cones frees plan selected
        ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).snd f,
      layerDegreePositiveBit (layerPrefixReturnShotCount cones frees plan
        ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).fst f r) ||
      layerDegreePositiveBit (layerFreshReturnShotCount cones frees plan selected
        ((layerPrefixConfigurationExtensionLabels plan selected unplaced ready).forward config).snd f r)) :=
  Prod.ext (layer_prefix_free_degree_update cones frees plan selected unplaced ready config f)
    (layer_prefix_return_shot_update cones frees plan selected unplaced ready config f r)

end ReducibleFlow.Formal

