module
public import LayerFutureHistoryKeys

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F G : Type w} {V : Type q}

open Classical

theorem layer_unique_selection_bound (vertices : FiniteListing V) (selected : V → Prop)
    (unique : ∀ a b, selected a → selected b → a = b) : selectionSize vertices.elements selected ≤ 1 := by
  rw [← selection_size_listing]
  let chosen := subtypeListing vertices selected
  change chosen.elements.length ≤ 1
  cases entries : chosen.elements with
  | nil => simp
  | cons a tail =>
    have fresh := (List.nodup_cons.mp (entries ▸ chosen.nodup)).1
    have empty : tail = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro b member
      have equal : a = b := Subtype.ext (unique a.val b.val a.property b.property)
      exact fresh (equal.symm ▸ member))
    simp [empty]

theorem layer_prefix_tracked_return_shot_bound (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan) (f : F) :
    (layerPrefixTrackedValues cones frees plan history).returnShots f ≤ 1 := by
  change (match plan.ret with
    | none => 0
    | some r => layerPrefixReturnShotCount cones frees plan history f r) ≤ 1
  cases plan.ret with
  | none => simp
  | some r =>
    exact layer_unique_selection_bound (layerPlacedNodeListing cones frees plan) _
      (fun a b first second => Subtype.ext (first.1.trans second.1.symm))

theorem layer_prefix_tracked_return_direct_bound (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan) :
    (layerPrefixTrackedValues cones frees plan history).returnDirect ≤ 1 := by
  change (match plan.ret with
    | none => 0
    | some r => selectionSize (layerPlacedNodeListing cones frees plan).elements
        (fun target => target.val = .inr r ∧ (history.val target).val.direct = true)) ≤ 1
  cases plan.ret with
  | none => simp
  | some r =>
    exact layer_unique_selection_bound (layerPlacedNodeListing cones frees plan) _
      (fun a b first second => Subtype.ext (first.1.trans second.1.symm))

theorem layer_small_count_positive_bit_injective (first second : Nat)
    (firstBound : first ≤ 1) (secondBound : second ≤ 1)
    (same : layerDegreePositiveBit first = layerDegreePositiveBit second) : first = second := by
  have flags := Bool.eq_iff_iff.mp same
  simp only [layerDegreePositiveBit, decide_eq_true_eq] at flags
  omega

noncomputable def layerPrefixRefinedClass (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan) (f : F) : Nat × Bool :=
  ((layerPrefixTrackedValues cones frees plan history).degree f,
    layerDegreePositiveBit ((layerPrefixTrackedValues cones frees plan history).returnShots f))

/-- Equality of actual refined cohort/class populations constructs the
free-label map and reconstructs the return-edge counts from their bits. -/
noncomputable def layerPrefixPopulationStateLabels (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstHistory : LayerGoodPrefixConfiguration first) (secondHistory : LayerGoodPrefixConfiguration second)
    (focus : ∀ c, second.focus c = first.focus c)
    (cohorts : ∀ c, layerPlacementCohort second (.inl c) = layerPlacementCohort first (.inl c))
    (initial : second.depth = 0 ↔ first.depth = 0)
    (direct : (layerPrefixTrackedValues cones secondFrees second secondHistory).direct =
      (layerPrefixTrackedValues cones firstFrees first firstHistory).direct)
    (returnDirect : layerDegreePositiveBit ((layerPrefixTrackedValues cones secondFrees second secondHistory).returnDirect) =
      layerDegreePositiveBit ((layerPrefixTrackedValues cones firstFrees first firstHistory).returnDirect))
    (same : ∀ tag, (tagFiberListing firstFrees (layerFreeCohortValueTag first
        (layerPrefixRefinedClass cones firstFrees first firstHistory)) tag).elements.length =
      (tagFiberListing secondFrees (layerFreeCohortValueTag second
        (layerPrefixRefinedClass cones secondFrees second secondHistory)) tag).elements.length) :
    {labels : LabelIso F G // LayerCohortStateMatch labels first second ∧
      LayerTrackedValuesMatch labels (layerPrefixTrackedValues cones firstFrees first firstHistory)
        (layerPrefixTrackedValues cones secondFrees second secondHistory)} := by
  let colored := equalLayerCohortValuePopulationLabels firstFrees secondFrees first second
    (layerPrefixRefinedClass cones firstFrees first firstHistory)
    (layerPrefixRefinedClass cones secondFrees second secondHistory) focus cohorts initial same
  refine ⟨colored.val, colored.property.1, direct, ?_, ?_, ?_⟩
  · exact layer_small_count_positive_bit_injective _ _
      (layer_prefix_tracked_return_direct_bound cones secondFrees second secondHistory)
      (layer_prefix_tracked_return_direct_bound cones firstFrees first firstHistory) returnDirect
  · intro f
    exact congrArg Prod.fst (colored.property.2 f)
  · intro f
    exact layer_small_count_positive_bit_injective _ _
      (layer_prefix_tracked_return_shot_bound cones secondFrees second secondHistory (colored.val.forward f))
      (layer_prefix_tracked_return_shot_bound cones firstFrees first firstHistory f)
      (congrArg Prod.snd (colored.property.2 f))

theorem layer_prefix_population_future_tables (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstHistory : LayerGoodPrefixConfiguration first) (secondHistory : LayerGoodPrefixConfiguration second)
    (focus : ∀ c, second.focus c = first.focus c)
    (cohorts : ∀ c, layerPlacementCohort second (.inl c) = layerPlacementCohort first (.inl c))
    (initial : second.depth = 0 ↔ first.depth = 0)
    (direct : (layerPrefixTrackedValues cones secondFrees second secondHistory).direct =
      (layerPrefixTrackedValues cones firstFrees first firstHistory).direct)
    (returnDirect : layerDegreePositiveBit ((layerPrefixTrackedValues cones secondFrees second secondHistory).returnDirect) =
      layerDegreePositiveBit ((layerPrefixTrackedValues cones firstFrees first firstHistory).returnDirect))
    (same : ∀ tag, (tagFiberListing firstFrees (layerFreeCohortValueTag first
        (layerPrefixRefinedClass cones firstFrees first firstHistory)) tag).elements.length =
      (tagFiberListing secondFrees (layerFreeCohortValueTag second
        (layerPrefixRefinedClass cones secondFrees second secondHistory)) tag).elements.length)
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFuturePlainTable cones firstFrees layers first
      (layerPrefixTrackedValues cones firstFrees first firstHistory) key =
        layerFuturePlainTable cones secondFrees layers second
          (layerPrefixTrackedValues cones secondFrees second secondHistory) key ∧
    layerFutureRefinedTable cones firstFrees layers first
      (layerPrefixTrackedValues cones firstFrees first firstHistory) key histogram =
        layerFutureRefinedTable cones secondFrees layers second
          (layerPrefixTrackedValues cones secondFrees second secondHistory) key histogram := by
  let labels := layerPrefixPopulationStateLabels cones firstFrees secondFrees first second
    firstHistory secondHistory focus cohorts initial direct returnDirect same
  exact ⟨layer_future_plain_table_transport cones firstFrees secondFrees labels.val layers first second
      labels.property.1 _ _ labels.property.2 key,
    layer_future_refined_table_transport cones firstFrees secondFrees labels.val layers first second
      labels.property.1 _ _ labels.property.2 key histogram⟩

/-- Reachable nonempty-layer prefixes recover the first-layer flag from
placement populations; an arbitrary padded-depth plan need not do so. -/
def LayerPrefixInitialBoundary (plan : LayerPrefixPlan C F) : Prop :=
  plan.depth = 0 ↔ ∀ node, plan.position node = 0

theorem layer_selection_successor_initial_boundary (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) : LayerPrefixInitialBoundary (layerSelectionSuccessor plan selected) := by
  constructor
  · intro zero
    change plan.depth + 1 = 0 at zero
    omega
  · intro allZero
    obtain ⟨node, chosen⟩ := selected.property.2.2
    have rank := layer_prefix_next_selected_position plan selected.val
      selected.property.1 selected.property.2.1 node chosen
    have zero := allZero node
    change (layerPrefixNextPlan plan selected.val selected.property.1 selected.property.2.1).position node = 0 at zero
    omega

theorem layer_cohort_first_flag_from_boundary (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstBoundary : LayerPrefixInitialBoundary first) (secondBoundary : LayerPrefixInitialBoundary second)
    (cohorts : ∀ node, layerPlacementCohort second ((layerFreeNodeLabels labels).forward node) =
      layerPlacementCohort first node) : second.depth = 0 ↔ first.depth = 0 := by
  have zeroIff : ∀ node, second.position ((layerFreeNodeLabels labels).forward node) = 0 ↔ first.position node = 0 := by
    intro node
    rw [← layer_placement_cohort_unplaced, cohorts, layer_placement_cohort_unplaced]
  rw [show second.depth = 0 ↔ ∀ node, second.position node = 0 from secondBoundary,
    show first.depth = 0 ↔ ∀ node, first.position node = 0 from firstBoundary]
  constructor
  · intro allZero node
    exact (zeroIff node).mp (allZero _)
  · intro allZero node
    have zero := (zeroIff ((layerFreeNodeLabels labels).backward node)).mpr (allZero _)
    rw [(layerFreeNodeLabels labels).right_inverse] at zero
    exact zero

end ReducibleFlow.Formal

