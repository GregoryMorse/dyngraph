module
public import LayerPlainProductionSelectionDomain
public import LayerGlobalParameterSuccessor
public import ComputablePopulationMatrices

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

abbrev LayerPlainProductionRawRecord (cache : LayerPlainProductionCacheData C) :=
  ((C → Bool) × Bool) × Fin (cache.unplacedPhysical + 1)

/-- Independent executable rectangle: each Boolean cone mask, return
bit and bounded fresh count occurs once. Ordinary free labels are absent. -/
def layerPlainProductionRawRecordListing [DecidableEq C] (cones : FiniteListing C)
    (cache : LayerPlainProductionCacheData C) : FiniteListing (LayerPlainProductionRawRecord cache) :=
  productListing
    (productListing (computablePiListing cones (fun _ => boolListing) (fun _ => false)) boolListing)
    (finListing (cache.unplacedPhysical + 1))

def layerPlainProductionRecordCheck [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) : Bool :=
  layerPlainProductionSelectionCheck cones focus cache record.fst.fst record.snd.val record.fst.snd

abbrev LayerPlainProductionRecord [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :=
  {record : LayerPlainProductionRawRecord cache // layerPlainProductionRecordCheck cones focus cache record = true}

/-- Filter and attach preserve the independent rectangle's exact
multiplicity. There is no deduplication by choice or predicate equality. -/
def layerPlainProductionRecordListing [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C) :
    FiniteListing (LayerPlainProductionRecord cones focus cache) where
  elements := ((layerPlainProductionRawRecordListing cones cache).elements.filter
    (layerPlainProductionRecordCheck cones focus cache)).attach.map
      (fun record => ⟨record.val, (List.mem_filter.mp record.property).2⟩)
  nodup := by
    let filtered := (layerPlainProductionRawRecordListing cones cache).elements.filter
      (layerPlainProductionRecordCheck cones focus cache)
    have clean : filtered.Nodup := (layerPlainProductionRawRecordListing cones cache).nodup.filter _
    have attached : filtered.attach.Nodup := by
      have mapped : (filtered.attach.map Subtype.val).Nodup := by
        rw [List.attach_map_subtype_val]
        exact clean
      exact List.Pairwise.of_map Subtype.val
        (fun first second different same => different (congrArg Subtype.val same)) mapped
    apply List.Pairwise.map _ _ attached
    intro first second different same
    apply different
    exact Subtype.ext (congrArg (fun record : LayerPlainProductionRecord cones focus cache => record.val) same)
  complete record := by
    have member := List.mem_filter.mpr
      ⟨(layerPlainProductionRawRecordListing cones cache).complete record.val, record.property⟩
    exact List.mem_map.mpr ⟨⟨record.val, member⟩, List.mem_attach _ _, Subtype.ext rfl⟩

def layerPlainProductionRecordKey (cache : LayerPlainProductionCacheData C)
    (record : LayerPlainProductionRawRecord cache) : LayerRawSelectionParameter C :=
  layerPlainProductionSelectionKey record.fst.fst record.snd.val record.fst.snd

noncomputable def layerPlainProductionRecordToParameter [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (record : LayerPlainProductionRecord cones plan.focus
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old))) :
    LayerSelectionParameter frees plan :=
  ⟨layerPlainProductionRecordKey _ record.val,
    (layer_plain_production_selection_spec_iff frees plan old valid guard
      record.val.fst.fst record.val.snd.val record.val.fst.snd).mpr
        ((layer_plain_production_selection_check_iff cones plan.focus _
          record.val.fst.fst record.val.snd.val record.val.fst.snd).mp record.property)⟩

open Classical

noncomputable def layerPlainParameterRecord (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (parameter : LayerSelectionParameter frees plan) :
    LayerPlainProductionRawRecord (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) :=
  ((fun c => decide (parameter.val.fst.fst c), parameter.val.fst.snd),
    ⟨parameter.val.snd, Nat.lt_succ_of_le (by
      rw [layer_plain_production_unplaced_selection_count frees plan old valid]
      exact parameter.property.freshBound)⟩)

theorem layer_plain_parameter_record_key (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (parameter : LayerSelectionParameter frees plan) :
    layerPlainProductionRecordKey _ (layerPlainParameterRecord frees plan old valid parameter) = parameter.val := by
  apply Prod.ext
  · apply Prod.ext
    · funext c
      change (decide (parameter.val.fst.fst c) = true) = parameter.val.fst.fst c
      exact decide_eq_true_eq
    · rfl
  · rfl

noncomputable def layerPlainParameterToProductionRecord [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (parameter : LayerSelectionParameter frees plan) :
    LayerPlainProductionRecord cones plan.focus
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) := by
  let record := layerPlainParameterRecord frees plan old valid parameter
  refine ⟨record, ?_⟩
  apply (layer_plain_production_selection_check_iff cones plan.focus _
    record.fst.fst record.snd.val record.fst.snd).mpr
  apply (layer_plain_production_selection_spec_iff frees plan old valid guard
    record.fst.fst record.snd.val record.fst.snd).mp
  change LayerSelectionParameterSpec frees plan (layerPlainProductionRecordKey _ record)
  rw [layer_plain_parameter_record_key]
  exact parameter.property

theorem layer_plain_production_parameter_inverse [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (record : LayerPlainProductionRecord cones plan.focus
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old))) :
    layerPlainParameterToProductionRecord cones frees plan old valid guard
      (layerPlainProductionRecordToParameter cones frees plan old valid guard record) = record := by
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · funext c
      apply Bool.eq_iff_iff.mpr
      dsimp only [layerPlainParameterToProductionRecord, layerPlainParameterRecord,
        layerPlainProductionRecordToParameter, layerPlainProductionRecordKey,
        layerPlainProductionSelectionKey]
      letI : Decidable (record.val.fst.fst c = true) := Classical.propDecidable _
      constructor
      · intro hit
        exact of_decide_eq_true hit
      · intro hit
        exact decide_eq_true hit
    · rfl
  · apply Fin.ext
    rfl

theorem layer_plain_parameter_production_inverse [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (parameter : LayerSelectionParameter frees plan) :
    layerPlainProductionRecordToParameter cones frees plan old valid guard
      (layerPlainParameterToProductionRecord cones frees plan old valid guard parameter) = parameter :=
  Subtype.ext (layer_plain_parameter_record_key frees plan old valid parameter)

noncomputable def layerPlainProductionParameterLabels [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations) :
    LabelIso (LayerPlainProductionRecord cones plan.focus
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)))
        (LayerSelectionParameter frees plan) where
  forward := layerPlainProductionRecordToParameter cones frees plan old valid guard
  backward := layerPlainParameterToProductionRecord cones frees plan old valid guard
  left_inverse := layer_plain_production_parameter_inverse cones frees plan old valid guard
  right_inverse := layer_plain_parameter_production_inverse cones frees plan old valid guard

/-- Arbitrary continuation-sensitive weights are preserved, not merely
the number of checked records. -/
theorem layer_plain_production_record_weighted_sum [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (value : LayerSelectionParameter frees plan → Int) :
    ((layerPlainProductionRecordListing cones plan.focus
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old))).elements.map (fun record =>
        (Binomial (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)).unplacedPhysical
          record.val.snd.val : Int) *
            value (layerPlainProductionRecordToParameter cones frees plan old valid guard record))).sum =
    ((layerSelectionParameterListing cones frees plan).elements.map (fun parameter =>
      (Binomial (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)).unplacedPhysical
        parameter.val.snd : Int) * value parameter)).sum := by
  exact weighted_sum_relabel_integer _ _ (layerPlainProductionParameterLabels cones frees plan old valid guard)
    _ _ (fun _ => rfl)

/-- The whole plain successor is now summed over the independently
generated, duplicate-free numeric record list with exact binomial
weights. The inner regime/future value still has its mathematical
specification; this is not yet the terminating memoized evaluator. -/
theorem layer_future_plain_production_record_successor [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees (layers + 1) plan old key =
      ((layerPlainProductionRecordListing cones plan.focus
        (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old))).elements.map (fun record =>
          (Binomial (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)).unplacedPhysical
            record.val.snd.val : Int) *
          layerPlainRegimeHistogramStep cones frees layers plan
            (layerSelectionParameterSample frees plan
              (layerPlainProductionRecordToParameter cones frees plan old valid guard record)) old key)).sum := by
  rw [layer_future_plain_parameter_histogram_successor cones frees layers plan old valid key]
  rw [← layer_plain_production_unplaced_selection_count frees plan old valid]
  exact (layer_plain_production_record_weighted_sum cones frees plan old valid guard
    (fun parameter => layerPlainRegimeHistogramStep cones frees layers plan
      (layerSelectionParameterSample frees plan parameter) old key)).symm

end ReducibleFlow.Formal

