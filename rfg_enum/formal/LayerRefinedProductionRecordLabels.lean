module
public import LayerRefinedProductionZeroCompiler
public import LayerPlainProductionCountRecordLabels

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- The represented prefix's independent executable records are in
bijection with every feasible literal cone/return/fresh selection key. -/
noncomputable def layerRefinedProductionRecordParameterLabels [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) :
    LabelIso (LayerPlainProductionRecord cones plan.focus (layerRefinedProductionCachePlain cache))
      (LayerSelectionParameter frees plan) :=
  (layerPlainProductionRecordCacheLabels cones plan.focus (layerRefinedProductionCachePlain cache)
    (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value))
    (layer_refined_production_prefix_plain_cache frees plan value idle cache rep)).trans
      (layerPlainProductionParameterLabels cones frees plan value idle
        (layer_refined_production_prefix_plain_population_guard frees plan value idle cache rep))

theorem layer_refined_production_record_parameter_key [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (record : LayerPlainProductionRecord cones plan.focus (layerRefinedProductionCachePlain cache)) :
    ((layerRefinedProductionRecordParameterLabels cones frees plan value idle cache rep).forward record).val =
      layerPlainProductionRecordKey (layerRefinedProductionCachePlain cache) record.val := by
  dsimp only [layerRefinedProductionRecordParameterLabels, LabelIso.trans,
    layerPlainProductionParameterLabels, layerPlainProductionRecordToParameter]
  exact layer_plain_record_cache_labels_key cones plan.focus (layerRefinedProductionCachePlain cache)
    (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value))
    (layer_refined_production_prefix_plain_cache frees plan value idle cache rep) record

noncomputable def layerRefinedProductionRecordSample [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (record : LayerPlainProductionRecord cones plan.focus (layerRefinedProductionCachePlain cache)) :
    LayerNextSelection plan :=
  layerSelectionParameterSample frees plan
    ((layerRefinedProductionRecordParameterLabels cones frees plan value idle cache rep).forward record)

theorem layer_refined_production_record_sample_key [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (record : LayerPlainProductionRecord cones plan.focus (layerRefinedProductionCachePlain cache)) :
    layerFreshSelectionKey frees plan (layerRefinedProductionRecordSample cones frees plan value idle cache rep record) =
      layerPlainProductionSelectionKey record.val.fst.fst record.val.snd.val record.val.fst.snd :=
  (layer_selection_parameter_sample_key frees plan
    ((layerRefinedProductionRecordParameterLabels cones frees plan value idle cache rep).forward record)).trans
    (layer_refined_production_record_parameter_key cones frees plan value idle cache rep record)

theorem layer_refined_production_prefix_fresh_budget (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) :
    selectionSize frees.elements (LayerFreshAllowed plan) = cache.unplacedPhysical :=
  (layer_plain_production_unplaced_selection_count frees plan value idle).symm.trans
    (congrArg LayerPlainProductionCacheData.unplacedPhysical
      (layer_refined_production_prefix_plain_cache frees plan value idle cache rep).symm)

/-- Every literal refined next selection is counted once in its checked
numeric record, with the exact binomial number of fresh-label subsets. -/
theorem layer_refined_production_record_signed_successor [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedRelativeTable cones frees (layers + 1) plan value key histogram =
      ((layerPlainProductionRecordListing cones plan.focus (layerRefinedProductionCachePlain cache)).elements.map
        (fun record => (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
          layerFutureRefinedSignedStep cones frees layers plan
            (layerRefinedProductionRecordSample cones frees plan value idle cache rep record)
            (layerRelativeRefinedValue value)
            (layerRefinedRelativeQuery (layerTrackedReturnIndegree frees value) key) histogram)).sum := by
  have normalizedIdle : LayerIdleSourceCounterInvariant plan (layerRelativeRefinedValue value) := idle
  rw [layer_refined_relative_table_spec,
    layer_future_refined_fresh_selection_successor cones frees layers plan (layerRelativeRefinedValue value)
      normalizedIdle _ histogram,
    layer_refined_production_prefix_fresh_budget frees plan value idle cache rep]
  let labels := (layerRefinedProductionRecordParameterLabels cones frees plan value idle cache rep).trans
    (layerSelectionParameterClassLabels frees plan)
  apply (weighted_sum_relabel_integer
    (layerPlainProductionRecordListing cones plan.focus (layerRefinedProductionCachePlain cache))
    (layerFreshSelectionClassListing cones frees plan) labels _ _ ?_).symm
  intro record
  have parameterKey := layer_refined_production_record_parameter_key cones frees plan value idle cache rep record
  have fresh := congrArg (fun parameter : LayerRawSelectionParameter C => parameter.snd) parameterKey
  have realized := layer_fresh_selection_refined_realization cones frees layers plan
    (layerRelativeRefinedValue value) normalizedIdle
    (layerRefinedRelativeQuery (layerTrackedReturnIndegree frees value) key) histogram
    (layerRefinedProductionRecordSample cones frees plan value idle cache rep record)
  dsimp only [layerRefinedProductionRecordSample] at realized
  rw [layer_selection_parameter_sample_tag] at realized
  dsimp only [labels, LabelIso.trans, layerSelectionParameterClassLabels]
  change (Binomial cache.unplacedPhysical record.val.snd.val : Int) * _ =
    (Binomial cache.unplacedPhysical
      ((layerRefinedProductionRecordParameterLabels cones frees plan value idle cache rep).forward record).val.snd : Int) * _
  rw [fresh]
  exact congrArg (fun total => (Binomial cache.unplacedPhysical record.val.snd.val : Int) * total) realized.symm

end ReducibleFlow.Formal

