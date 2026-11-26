module
public import LayerRefinedTerminalEvaluation
public import LayerPlainFutureState

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F G : Type w}

open Classical

noncomputable def layerRefinedTrackedClass (value : LayerTrackedValues F) (f : F) : Nat × Bool :=
  (value.degree f, layerDegreePositiveBit (value.returnShots f))

/-- Construct the future-state labels for arbitrary counter states.
No accepted past edge history is required. The one-shot bounds are
explicit because refined classes store return counts as Boolean bits. -/
noncomputable def layerRefinedValuePopulationLabels (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (firstShot : ∀ f, firstValue.returnShots f ≤ 1) (secondShot : ∀ g, secondValue.returnShots g ≤ 1)
    (firstReturn : firstValue.returnDirect ≤ 1) (secondReturn : secondValue.returnDirect ≤ 1)
    (focus : ∀ c, second.focus c = first.focus c)
    (cohorts : ∀ c, layerPlacementCohort second (.inl c) = layerPlacementCohort first (.inl c))
    (initial : second.depth = 0 ↔ first.depth = 0)
    (direct : secondValue.direct = firstValue.direct)
    (returnDirect : layerDegreePositiveBit secondValue.returnDirect = layerDegreePositiveBit firstValue.returnDirect)
    (same : ∀ tag, (tagFiberListing firstFrees
        (layerFreeCohortValueTag first (layerRefinedTrackedClass firstValue)) tag).elements.length =
      (tagFiberListing secondFrees
        (layerFreeCohortValueTag second (layerRefinedTrackedClass secondValue)) tag).elements.length) :
    {labels : LabelIso F G // LayerCohortStateMatch labels first second ∧
      LayerTrackedValuesMatch labels firstValue secondValue} := by
  let colored := equalLayerCohortValuePopulationLabels firstFrees secondFrees first second
    (layerRefinedTrackedClass firstValue) (layerRefinedTrackedClass secondValue) focus cohorts initial same
  refine ⟨colored.val, colored.property.1, direct, ?_, ?_, ?_⟩
  · exact layer_small_count_positive_bit_injective _ _ secondReturn firstReturn returnDirect
  · intro f
    exact congrArg Prod.fst (colored.property.2 f)
  · intro f
    exact layer_small_count_positive_bit_injective _ _ (secondShot (colored.val.forward f)) (firstShot f)
      (congrArg Prod.snd (colored.property.2 f))

theorem layer_refined_counter_population_complete_future (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (firstShot : ∀ f, firstValue.returnShots f ≤ 1) (secondShot : ∀ g, secondValue.returnShots g ≤ 1)
    (firstReturn : firstValue.returnDirect ≤ 1) (secondReturn : secondValue.returnDirect ≤ 1)
    (focus : ∀ c, second.focus c = first.focus c)
    (cohorts : ∀ c, layerPlacementCohort second (.inl c) = layerPlacementCohort first (.inl c))
    (initial : second.depth = 0 ↔ first.depth = 0)
    (direct : secondValue.direct = firstValue.direct)
    (returnDirect : layerDegreePositiveBit secondValue.returnDirect = layerDegreePositiveBit firstValue.returnDirect)
    (same : ∀ tag, (tagFiberListing firstFrees
        (layerFreeCohortValueTag first (layerRefinedTrackedClass firstValue)) tag).elements.length =
      (tagFiberListing secondFrees
        (layerFreeCohortValueTag second (layerRefinedTrackedClass secondValue)) tag).elements.length)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFuturePlainEvaluation cones firstFrees first firstValue key =
      layerFuturePlainEvaluation cones secondFrees second secondValue key ∧
    layerFutureRefinedPopulationEvaluation cones firstFrees first firstValue key histogram =
      layerFutureRefinedPopulationEvaluation cones secondFrees second secondValue key histogram := by
  let labels := layerRefinedValuePopulationLabels firstFrees secondFrees first second firstValue secondValue
    firstShot secondShot firstReturn secondReturn focus cohorts initial direct returnDirect same
  have futures := layer_future_complete_evaluations_transport cones firstFrees secondFrees labels.val
    first second labels.property.1 firstValue secondValue labels.property.2 key histogram
  constructor
  · exact futures.1
  · rw [layer_future_refined_population_evaluation, layer_future_refined_population_evaluation]
    exact futures.2

noncomputable def layerPlainValuePopulationLabels (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (focus : ∀ c, second.focus c = first.focus c)
    (cohorts : ∀ c, layerPlacementCohort second (.inl c) = layerPlacementCohort first (.inl c))
    (initial : second.depth = 0 ↔ first.depth = 0)
    (direct : secondValue.direct = firstValue.direct)
    (returnDirect : layerDegreePositiveBit secondValue.returnDirect = layerDegreePositiveBit firstValue.returnDirect)
    (indegree : layerTrackedReturnIndegree secondFrees secondValue = layerTrackedReturnIndegree firstFrees firstValue)
    (same : ∀ tag, (tagFiberListing firstFrees (layerFreeCohortValueTag first
        (fun f => layerDegreePositiveBit (firstValue.degree f))) tag).elements.length =
      (tagFiberListing secondFrees (layerFreeCohortValueTag second
        (fun f => layerDegreePositiveBit (secondValue.degree f))) tag).elements.length) :
    {labels : LabelIso F G // LayerCohortStateMatch labels first second ∧
      LayerPlainValuesMatch firstFrees secondFrees labels firstValue secondValue} := by
  let colored := equalLayerCohortValuePopulationLabels firstFrees secondFrees first second
    (fun f => layerDegreePositiveBit (firstValue.degree f))
    (fun f => layerDegreePositiveBit (secondValue.degree f)) focus cohorts initial same
  exact ⟨colored.val, colored.property.1, direct, returnDirect, indegree, colored.property.2⟩

theorem layer_plain_counter_population_complete_future (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (focus : ∀ c, second.focus c = first.focus c)
    (cohorts : ∀ c, layerPlacementCohort second (.inl c) = layerPlacementCohort first (.inl c))
    (initial : second.depth = 0 ↔ first.depth = 0)
    (direct : secondValue.direct = firstValue.direct)
    (returnDirect : layerDegreePositiveBit secondValue.returnDirect = layerDegreePositiveBit firstValue.returnDirect)
    (indegree : layerTrackedReturnIndegree secondFrees secondValue = layerTrackedReturnIndegree firstFrees firstValue)
    (same : ∀ tag, (tagFiberListing firstFrees (layerFreeCohortValueTag first
        (fun f => layerDegreePositiveBit (firstValue.degree f))) tag).elements.length =
      (tagFiberListing secondFrees (layerFreeCohortValueTag second
        (fun f => layerDegreePositiveBit (secondValue.degree f))) tag).elements.length)
    (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones firstFrees first firstValue key =
      layerFuturePlainEvaluation cones secondFrees second secondValue key := by
  let labels := layerPlainValuePopulationLabels firstFrees secondFrees first second firstValue secondValue
    focus cohorts initial direct returnDirect indegree same
  exact layer_plain_future_complete_evaluation_transport cones firstFrees secondFrees labels.val
    first second labels.property.1 firstValue secondValue labels.property.2 key

def layerRelativePlainValue (value : LayerTrackedValues F) : LayerTrackedValues F :=
  ⟨0, 0, value.degree, fun _ => 0⟩

theorem layer_plain_relative_population_complete_future (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (focus : ∀ c, second.focus c = first.focus c)
    (cohorts : ∀ c, layerPlacementCohort second (.inl c) = layerPlacementCohort first (.inl c))
    (initial : second.depth = 0 ↔ first.depth = 0)
    (same : ∀ tag, (tagFiberListing firstFrees (layerFreeCohortValueTag first
        (fun f => layerDegreePositiveBit (firstValue.degree f))) tag).elements.length =
      (tagFiberListing secondFrees (layerFreeCohortValueTag second
        (fun f => layerDegreePositiveBit (secondValue.degree f))) tag).elements.length)
    (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones firstFrees first (layerRelativePlainValue firstValue) key =
      layerFuturePlainEvaluation cones secondFrees second (layerRelativePlainValue secondValue) key := by
  apply layer_plain_counter_population_complete_future cones firstFrees secondFrees first second
    (layerRelativePlainValue firstValue) (layerRelativePlainValue secondValue) focus cohorts initial rfl rfl ?_ same key
  change (secondFrees.elements.map (fun _ => (0 : Nat))).sum =
    (firstFrees.elements.map (fun _ => (0 : Nat))).sum
  rw [sum_map_zero_weights, sum_map_zero_weights]

end ReducibleFlow.Formal

