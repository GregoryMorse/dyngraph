module
public import LayerPlainCountNumericalSuccessor
public import LayerPlainCountMatrixContinuation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

theorem layer_plain_raw_numeric_cohort_support [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0)
    (tag : LayerPlainMergedSourceTag)
    (positive : 0 < layerNumericPlainRawPopulationPushforward (fun source cell => (matrix source cell).val) tag) :
    LayerPlainCohortDepthSupport (plan.depth + 1) tag.fst.fst := by
  have guard := (layerPlainRawCountSuccessor frees plan selected old summary matrix).cohortSupport tag
  rw [layer_plain_raw_count_successor_population frees plan selected old summary matrix supported tag] at guard
  exact guard positive

theorem layer_plain_raw_numeric_return_bound [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0) :
    numericPopulationMarkedCount layerPlainMergedSourceTagListing
      (layerNumericPlainRawPopulationPushforward (fun source cell => (matrix source cell).val))
      (fun tag => tag.fst.snd) ≤ 1 := by
  have populations := funext (layer_plain_raw_count_successor_population frees plan selected old summary matrix supported)
  have bound := (layerPlainRawCountSuccessor frees plan selected old summary matrix).returnBound
  rw [populations] at bound
  exact bound

/-- Model-to-executable bridge. Every data field is computed by the direct
numerical successor. Labeled row allocation appears only in erased proofs
of the numerical support guards, never in the successor's data. -/
noncomputable def layerPlainSupportedNumericalSuccessor [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    LayerPlainCountState C :=
  layerPlainCountNumericalSuccessor (layerPlainCountStateOfPlan frees plan old) chosen
    (layerNumericPlainRawPopulationPushforward (fun source cell => (matrix source cell).val))
    (fun c hit => selected.property.1 (.inl c) ((selectionMatch c).mp hit))
    (fun a c edge hit => selected.property.2.1 a c edge ((selectionMatch c).mp hit))
    (layer_plain_raw_numeric_cohort_support frees plan selected old summary matrix supported)
    (layer_plain_raw_numeric_return_bound frees plan selected old summary matrix supported)

theorem layer_plain_supported_numerical_successor_eq [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix supported chosen selectionMatch =
      layerPlainRawCountSuccessor frees plan selected old summary matrix := by
  apply layer_plain_count_state_ext
  · rfl
  · rfl
  · funext c
    change (if chosen c then plan.depth + 1 else plan.position (.inl c)) =
      layerPlacementNextPosition plan.position plan.depth selected.val (.inl c)
    by_cases hit : chosen c = true
    · simp [layerPlacementNextPosition, hit, (selectionMatch c).mp hit]
    · have miss : ¬ selected.val (.inl c) := fun selectedHit => hit ((selectionMatch c).mpr selectedHit)
      simp [layerPlacementNextPosition, hit, miss]
  · exact (funext (layer_plain_raw_count_successor_population frees plan selected old summary matrix supported)).symm

/-- Exact keyed continuation of every nonzero-weight raw matrix, now
using the direct numerical successor rather than allocating source cells. -/
theorem layer_plain_raw_numerical_future_lookup [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    layerPlainRawCanonicalFuture cones frees layers plan selected old summary key matrix =
      weightedTableLookup
        (layerPlainCountShiftedTable cones layers
          (layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix supported chosen selectionMatch)
          (layerPlainKeyShift (layerTrackedPlainKey frees old)
            (summary.direct, layerNumericPlainRawReturnIncrement (fun source cell => (matrix source cell).val),
              layerDegreePositiveBit summary.returnDirect))) key := by
  rw [layer_plain_supported_numerical_successor_eq frees plan selected old summary matrix supported chosen selectionMatch]
  exact layer_plain_raw_count_future_lookup cones frees layers plan selected old summary key matrix supported

end ReducibleFlow.Formal

