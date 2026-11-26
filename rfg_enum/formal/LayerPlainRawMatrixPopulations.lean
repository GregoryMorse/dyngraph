module
public import LayerPlainRawMatrixContinuation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

abbrev LayerPlainMergedSourceTag := (LayerPlacementCohort × Bool) × Bool

def layerNumericPlainMergedSourceTag (tag : LayerPlainSourceTag) (cell : Bool × Bool) :
    LayerPlainMergedSourceTag :=
  ((if tag.snd.snd then .previous else if tag.fst.fst = .unplaced then .unplaced else .older,
    tag.fst.snd), cell.fst)

def layerNumericPlainRawPopulationPushforward
    (counts : LayerPlainSourceTag → Bool × Bool → Nat) (target : LayerPlainMergedSourceTag) : Nat :=
  (layerPlainSourceTagListing.elements.map (fun tag =>
    (layerOutgoingCellClasses.elements.map (fun cell =>
      if layerNumericPlainMergedSourceTag tag cell = target then counts tag cell else 0)).sum)).sum

def layerNumericPlainRawReturnIncrement (counts : LayerPlainSourceTag → Bool × Bool → Nat) : Nat :=
  (layerPlainSourceTagListing.elements.map (fun tag =>
    (layerOutgoingCellClasses.elements.map (fun cell => counts tag cell * bitValue cell.snd)).sum)).sum

theorem layer_plain_raw_successor_tag_actual (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (cells : F → Bool × Bool) (f : F) :
    layerNumericPlainMergedSourceTag (layerCurrentPlainClass plan selected.val old f) (cells f) =
      layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
        (fun g => layerDegreePositiveBit ((layerPlainSummaryValues summary old cells).degree g)) f := by
  classical
  apply Prod.ext
  · apply Prod.ext
    · change (if decide (selected.val (.inr f)) then .previous
        else if layerPlacementCohort plan (.inr f) = .unplaced then .unplaced else .older) =
        layerPlacementCohort (layerPrefixNextPlan plan selected.val selected.property.1 selected.property.2.1) (.inr f)
      rw [layer_placement_cohort_next]
      by_cases chosen : selected.val (.inr f) <;> simp [chosen]
    · rfl
  · change (cells f).fst = layerDegreePositiveBit (bitValue (cells f).fst)
    cases (cells f).fst <;> rfl

theorem layer_plain_raw_population_pushforward_fiber (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (matrix : LayerPlainRawMatrix frees plan selected old) (target : LayerPlainMergedSourceTag) :
    fiberPopulationObservationCount frees layerPlainSourceTagListing (layerCurrentPlainClass plan selected old)
      (fun _ => Bool × Bool) (fun _ => layerOutgoingCellClasses) matrix layerNumericPlainMergedSourceTag target =
      layerNumericPlainRawPopulationPushforward (fun tag cell => (matrix tag cell).val) target := by
  classical
  unfold fiberPopulationObservationCount layerNumericPlainRawPopulationPushforward
  apply congrArg List.sum
  apply List.map_congr_left
  intro tag _
  apply congrArg List.sum
  apply List.map_congr_left
  intro cell _
  by_cases same : layerNumericPlainMergedSourceTag tag cell = target
  · rw [if_pos same, if_pos same]
  · rw [if_neg same, if_neg same]


theorem layer_plain_raw_population_pushforward_actual (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (cells : F → Bool × Bool)
    (target : LayerPlainMergedSourceTag) :
    (tagFiberListing frees (layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
      (fun f => layerDegreePositiveBit ((layerPlainSummaryValues summary old cells).degree f))) target).elements.length =
      layerNumericPlainRawPopulationPushforward
        (fun tag cell => (layerPlainRawMatrix frees plan selected.val old cells tag cell).val) target := by
  have count := fiber_population_observation_count frees layerPlainSourceTagListing
    (layerCurrentPlainClass plan selected.val old) (fun _ => Bool × Bool) (fun _ => layerOutgoingCellClasses) cells
    layerNumericPlainMergedSourceTag target
  have observations : (fun f => layerNumericPlainMergedSourceTag
      (layerCurrentPlainClass plan selected.val old f) (cells f)) =
      layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
        (fun f => layerDegreePositiveBit ((layerPlainSummaryValues summary old cells).degree f)) := by
    funext f
    exact layer_plain_raw_successor_tag_actual plan selected old summary cells f
  have lengths := congrArg (fun observation : F → LayerPlainMergedSourceTag =>
    (tagFiberListing frees observation target).elements.length) observations
  exact lengths.symm.trans (count.trans (layer_plain_raw_population_pushforward_fiber frees plan selected.val old
    (layerPlainRawMatrix frees plan selected.val old cells) target))

theorem layer_plain_raw_return_increment_actual (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F) (cells : F → Bool × Bool) :
    (frees.elements.map (fun f => bitValue (cells f).snd)).sum =
      layerNumericPlainRawReturnIncrement
        (fun tag cell => (layerPlainRawMatrix frees plan selected old cells tag cell).val) := by
  have grouped := fiber_function_weight_sum frees layerPlainSourceTagListing
    (layerCurrentPlainClass plan selected old) (fun _ => Bool × Bool) cells (fun _ cell => bitValue cell.snd)
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro tag _
  exact color_population_weighted_sum (tagFiberListing frees (layerCurrentPlainClass plan selected old) tag)
    layerOutgoingCellClasses (splitFiberFunction (layerCurrentPlainClass plan selected old) (fun _ => Bool × Bool) cells tag)
    (fun cell => bitValue cell.snd)

theorem layer_plain_raw_return_indegree_actual (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary) (cells : F → Bool × Bool) :
    layerTrackedReturnIndegree frees (layerPlainSummaryValues summary old cells) =
      layerTrackedReturnIndegree frees old +
        layerNumericPlainRawReturnIncrement
          (fun tag cell => (layerPlainRawMatrix frees plan selected old cells tag cell).val) := by
  change (frees.elements.map (fun f => old.returnShots f + bitValue (cells f).snd)).sum = _
  rw [sum_map_add_weights]
  exact congrArg (fun n => (frees.elements.map old.returnShots).sum + n)
    (layer_plain_raw_return_increment_actual frees plan selected old cells)

theorem layer_plain_raw_population_future_tables (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (first second : F → Bool × Bool)
    (populations : ∀ tag, layerNumericPlainRawPopulationPushforward
      (fun source cell => (layerPlainRawMatrix frees plan selected.val old first source cell).val) tag =
      layerNumericPlainRawPopulationPushforward
        (fun source cell => (layerPlainRawMatrix frees plan selected.val old second source cell).val) tag)
    (returnIncrement : layerNumericPlainRawReturnIncrement
      (fun source cell => (layerPlainRawMatrix frees plan selected.val old second source cell).val) =
      layerNumericPlainRawReturnIncrement
        (fun source cell => (layerPlainRawMatrix frees plan selected.val old first source cell).val))
    (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerPlainSummaryValues summary old first) key =
      layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerPlainSummaryValues summary old second) key := by
  let labels := layerPlainValuePopulationLabels frees frees
    (layerSelectionSuccessor plan selected) (layerSelectionSuccessor plan selected)
    (layerPlainSummaryValues summary old first) (layerPlainSummaryValues summary old second)
    (fun _ => rfl) (fun _ => rfl) Iff.rfl rfl rfl (by
      rw [layer_plain_raw_return_indegree_actual, layer_plain_raw_return_indegree_actual, returnIncrement]) (by
      intro tag
      rw [layer_plain_raw_population_pushforward_actual, layer_plain_raw_population_pushforward_actual]
      exact populations tag)
  exact layer_plain_future_table_transport cones frees frees labels.val layers _ _ labels.property.1
    _ _ labels.property.2 key

theorem layer_plain_raw_supported_population_future [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (first second : LayerPlainRawMatrix frees plan selected.val old)
    (firstSupported : layerPlainRawMatrixWeight frees plan selected.val old summary first ≠ 0)
    (secondSupported : layerPlainRawMatrixWeight frees plan selected.val old summary second ≠ 0)
    (populations : ∀ tag, layerNumericPlainRawPopulationPushforward (fun source cell => (first source cell).val) tag =
      layerNumericPlainRawPopulationPushforward (fun source cell => (second source cell).val) tag)
    (returnIncrement : layerNumericPlainRawReturnIncrement (fun source cell => (second source cell).val) =
      layerNumericPlainRawReturnIncrement (fun source cell => (first source cell).val)) :
    layerPlainRawCanonicalFuture cones frees layers plan selected old summary key first =
      layerPlainRawCanonicalFuture cones frees layers plan selected old summary key second := by
  apply layer_plain_raw_population_future_tables
  · intro tag
    rw [layer_plain_raw_canonical_supported frees plan selected.val old summary first firstSupported,
      layer_plain_raw_canonical_supported frees plan selected.val old summary second secondSupported]
    exact populations tag
  · rw [layer_plain_raw_canonical_supported frees plan selected.val old summary first firstSupported,
      layer_plain_raw_canonical_supported frees plan selected.val old summary second secondSupported]
    exact returnIncrement

end ReducibleFlow.Formal

