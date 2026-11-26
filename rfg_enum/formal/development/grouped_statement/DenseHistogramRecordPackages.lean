module
/- Exact checked-record transport to the direct histogram recurrence. -/
public import DenseHistogramRecurrenceModels
public import DenseHistogramTerminalPackages
public import PopulationRefinedPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

/-- The placement budget does not inspect class storage or histogram
counts, so this identity needs no validity or degree bound. -/
theorem dense_refined_remaining_encode {C : Type u} (cones : FiniteListing C)
    (width : Nat) (cache : LayerRefinedProductionCacheData C) :
    denseRefinedRemaining cones width (denseRefinedEncode cache)=layerRefinedProductionCacheRemaining cones cache := rfl

theorem dense_refined_record_encode {C : Type u} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (width : Nat)
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus width cache)
    (record : LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache))
    (lookup : DenseRefinedLookup C) key histogram :
    denseRefinedRecord cones focus width (denseRefinedEncode cache)
        record.val.fst.fst record.val.snd.val record.val.fst.snd lookup key histogram=
      populationSharedRefinedRecord cones focus width cache record
        (fun child => lookup (denseRefinedEncode child)) key histogram := by
  have bounded := layer_refined_production_classes_bound_mono _ _ width valid.degreeBound (Nat.sub_le _ _)
  have plain := dense_refined_plain_encode width cache bounded
  unfold denseRefinedRecord populationSharedRefinedRecord
  dsimp only
  rw [plain]
  split
  · rfl
  · apply congrArg (populationIncomingMass cones focus (layerRefinedProductionCachePlain cache)
      record.val.fst.fst record.val.snd.val record.val.fst.snd)
    funext summary
    let observe : DensePopulation → Int := fun output =>
      layerPlainProductionShiftLookup (summary.direct,output.snd,summary.returnDirect != 0) key
        (fun leaf => lookup (denseRefinedNext (denseRefinedEncode cache) record.val.fst.fst
          record.val.snd.val output.fst record.val.fst.snd) leaf histogram)
    change denseTwoCohortMass
      (width-layerRefinedProductionCacheRemaining cones cache)
      (width-layerRefinedProductionCacheRemaining cones cache+max summary.previousTargets summary.olderTargets)
      (layerRefinedProductionFixedChildCap cones width cache record.val.fst.fst record.val.snd.val record.val.fst.snd)
      summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn
      cache.previousPhysical (layerRefinedProductionClassHistogram cache.olderPhysical) observe=
        populationFixedRefinedClassMass cones width cache record.val.fst.fst record.val.snd.val record.val.fst.snd
          summary (fun outcome => observe (layerRefinedProductionInterpretClassKey outcome))
    exact dense_fixed_refined_histogram cones focus width cache valid _ _ _ summary observe

theorem dense_refined_step_encode {C : Type u} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (width : Nat)
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus width cache)
    (lookup : DenseRefinedLookup C) key histogram :
    denseRefinedStep cones focus width (denseRefinedEncode cache) lookup key histogram=
      populationSharedRefinedStep cones focus width cache
        (fun child => lookup (denseRefinedEncode child)) key histogram := by
  have bounded := layer_refined_production_classes_bound_mono _ _ width valid.degreeBound (Nat.sub_le _ _)
  have plain := dense_refined_plain_encode width cache bounded
  let mass (source : LayerPlainProductionCacheData C) : Int :=
    letI := scalar_records_finite cones focus source
    populationSum (fun record : LayerPlainProductionRecord cones focus source =>
      (cache.unplacedPhysical.choose record.val.snd.val : Int)*
        denseRefinedRecord cones focus width (denseRefinedEncode cache) record.val.fst.fst
          record.val.snd.val record.val.fst.snd lookup key histogram)
  change mass (denseRefinedPlain width (denseRefinedEncode cache))=_
  rw [plain]
  letI := scalar_records_finite cones focus (layerRefinedProductionCachePlain cache)
  unfold mass populationSharedRefinedStep
  apply congrArg populationSum
  funext record
  rw [native_binomial_eq_choose]
  exact congrArg (fun value : Int => (cache.unplacedPhysical.choose record.val.snd.val : Int)*value)
    (dense_refined_record_encode cones focus width cache valid record lookup key histogram)

end ReducibleFlow.Statement
