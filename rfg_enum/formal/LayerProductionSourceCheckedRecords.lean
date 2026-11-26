module
public import LayerProductionSourceRecords
public import NativeTagFiberLabels
public import FiniteMarkedSelection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerProductionSourceRecordCheck (size : Nat) (focus : Fin size → Option (Fin size))
    (cache : LayerPlainProductionCacheData (Fin size)) (record : LayerProductionSourceRawRecord size cache) : Bool :=
  layerPlainProductionRecordCheck (finListing size) focus cache
    ((layerProductionSourceRawRecordLabels size cache).forward record)

abbrev LayerProductionSourceRecord (size : Nat) (focus : Fin size → Option (Fin size))
    (cache : LayerPlainProductionCacheData (Fin size)) :=
  {record : LayerProductionSourceRawRecord size cache // layerProductionSourceRecordCheck size focus cache record = true}

/-- The source rectangle is filtered by the displayed feasible-selection
test. Its masks remain concrete words; no semantic family is enumerated. -/
def layerProductionSourceRecordListing (size : Nat) (focus : Fin size → Option (Fin size))
    (cache : LayerPlainProductionCacheData (Fin size)) : FiniteListing (LayerProductionSourceRecord size focus cache) :=
  nativeTagFiberListing (layerProductionSourceRawRecordListing size cache)
    (layerProductionSourceRecordCheck size focus cache) true

def layerProductionSourceRecordLabels (size : Nat) (focus : Fin size → Option (Fin size))
    (cache : LayerPlainProductionCacheData (Fin size)) :
    LabelIso (LayerProductionSourceRecord size focus cache) (LayerPlainProductionRecord (finListing size) focus cache) :=
  markedSubtypeLabels (layerProductionSourceRawRecordLabels size cache)
    (fun record => layerProductionSourceRecordCheck size focus cache record = true)
    (fun record => layerPlainProductionRecordCheck (finListing size) focus cache record = true)
    (fun _ => Iff.rfl)

/-- Every feasible source word/count/return record occurs once, with
all joint continuation weights preserved by decoding. -/
theorem layer_production_source_record_sum (size : Nat) (focus : Fin size → Option (Fin size))
    (cache : LayerPlainProductionCacheData (Fin size))
    (weight : LayerPlainProductionRecord (finListing size) focus cache → Int) :
    ((layerProductionSourceRecordListing size focus cache).elements.map
      (fun record => weight ((layerProductionSourceRecordLabels size focus cache).forward record))).sum =
      ((layerPlainProductionRecordListing (finListing size) focus cache).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ (layerProductionSourceRecordLabels size focus cache) _ _ (fun _ => rfl)

/-- Decoding retains the exact fresh count used in the source's
binomial label-choice factor, before applying an arbitrary future. -/
theorem layer_production_source_record_binomial_sum (size : Nat) (focus : Fin size → Option (Fin size))
    (cache : LayerPlainProductionCacheData (Fin size))
    (weight : LayerPlainProductionRecord (finListing size) focus cache → Int) :
    ((layerProductionSourceRecordListing size focus cache).elements.map (fun record =>
      (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
        weight ((layerProductionSourceRecordLabels size focus cache).forward record))).sum =
      ((layerPlainProductionRecordListing (finListing size) focus cache).elements.map (fun record =>
        (Binomial cache.unplacedPhysical record.val.snd.val : Int) * weight record)).sum :=
  layer_production_source_record_sum size focus cache
    (fun record => (Binomial cache.unplacedPhysical record.val.snd.val : Int) * weight record)

/-- The independent word loop computes the complete original plain
successor at an actual represented prefix, including all regime/future
weights and the choice of fresh labels. -/
theorem layer_future_plain_source_record_successor {F : Type} (size : Nat)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan (Fin size) F)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (key : Nat × Nat × Bool) :
    layerFuturePlainTable (finListing size) frees (layers + 1) plan old key =
      ((layerProductionSourceRecordListing size plan.focus
        (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old))).elements.map (fun record =>
        (Binomial (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)).unplacedPhysical
          record.val.snd.val : Int) *
        layerPlainRegimeHistogramStep (finListing size) frees layers plan
          (layerSelectionParameterSample frees plan
            (layerPlainProductionRecordToParameter (finListing size) frees plan old valid guard
              ((layerProductionSourceRecordLabels size plan.focus
                (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old))).forward record))) old key)).sum := by
  rw [layer_future_plain_production_record_successor (finListing size) frees layers plan old valid guard key]
  exact (layer_production_source_record_binomial_sum size plan.focus
    (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old))
    (fun record => layerPlainRegimeHistogramStep (finListing size) frees layers plan
      (layerSelectionParameterSample frees plan
        (layerPlainProductionRecordToParameter (finListing size) frees plan old valid guard record)) old key)).symm

end ReducibleFlow.Formal

