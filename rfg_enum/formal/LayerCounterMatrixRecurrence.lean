module
public import LayerCounterMatrixFutureState

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z q
variable {A : Type u} {B : Type w} {J : Type z}
variable {C : Type u} {F : Type w}

open Classical

/-- Descend a fiber-constant observation to its image, with an explicit
value on unrealized points. No surjectivity is assumed. -/
noncomputable def functionFiberValue (tag : A → B) (value : A → J) (fallback : J) (b : B) : J :=
  if hit : ∃ a, tag a = b then value (Classical.choose hit) else fallback

theorem function_fiber_value_at (tag : A → B) (value : A → J) (fallback : J)
    (constant : ∀ first second, tag first = tag second → value first = value second) (a : A) :
    functionFiberValue tag value fallback (tag a) = value a := by
  have hit : ∃ first, tag first = tag a := ⟨a, rfl⟩
  unfold functionFiberValue
  rw [dif_pos hit]
  exact constant (Classical.choose hit) a (Classical.choose_spec hit)

noncomputable def layerCounterMatrixPlainFuture (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime) (key : Nat × Nat × Bool) :
    LayerCounterDegreeMatrix cones frees plan selected.val old regimes → Int :=
  functionFiberValue (layerCounterDegreeMatrix cones frees plan selected.val old regimes)
    (fun cells => layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old cells) key) 0

noncomputable def layerCounterMatrixRefinedFuture (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    LayerCounterDegreeMatrix cones frees plan selected.val old regimes → Int :=
  functionFiberValue (layerCounterDegreeMatrix cones frees plan selected.val old regimes)
    (fun cells => layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old cells) key histogram) 0

theorem layer_counter_matrix_plain_realization (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime) (key : Nat × Nat × Bool)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f) :
    layerCounterMatrixPlainFuture cones frees layers plan selected old regimes key
      (layerCounterDegreeMatrix cones frees plan selected.val old regimes cells) =
      layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerCurrentDegreeValues cones frees plan selected regimes old cells) key :=
  function_fiber_value_at _ _ 0 (fun first second same =>
    layer_counter_matrix_plain_future cones frees layers plan selected old regimes first second same key) cells

theorem layer_counter_matrix_refined_realization (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f) :
    layerCounterMatrixRefinedFuture cones frees layers plan selected old regimes key histogram
      (layerCounterDegreeMatrix cones frees plan selected.val old regimes cells) =
      layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
        (layerCurrentDegreeValues cones frees plan selected regimes old cells) key histogram :=
  function_fiber_value_at _ _ 0 (fun first second same =>
    layer_counter_matrix_refined_future cones frees layers plan selected old regimes first second same key histogram) cells

theorem layer_counter_matrix_plain_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime) (key : Nat × Nat × Bool) :
    ((generalPiListing frees (layerCurrentDegreeCellListing cones frees plan selected.val regimes)).elements.map
      (fun cells => (frees.elements.map (fun f =>
        (layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (cells f) : Int))).prod *
          layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
            (layerCurrentDegreeValues cones frees plan selected regimes old cells) key)).sum =
      ((layerCounterDegreeMatrixListing cones frees plan selected.val old regimes).elements.map (fun matrix =>
        (layerCounterDegreeMatrixCoefficient cones frees plan selected.val old regimes matrix : Int) *
          layerCounterMatrixPlainFuture cones frees layers plan selected old regimes key matrix)).sum := by
  have grouped := layer_counter_degree_matrix_weighted_sum cones frees plan selected.val old regimes
    (layerCounterMatrixPlainFuture cones frees layers plan selected old regimes key)
  rw [← grouped]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cells _
  rw [layer_counter_matrix_plain_realization]

theorem layer_counter_matrix_refined_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    ((generalPiListing frees (layerCurrentDegreeCellListing cones frees plan selected.val regimes)).elements.map
      (fun cells => (frees.elements.map (fun f =>
        (layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (cells f) : Int))).prod *
          layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
            (layerCurrentDegreeValues cones frees plan selected regimes old cells) key histogram)).sum =
      ((layerCounterDegreeMatrixListing cones frees plan selected.val old regimes).elements.map (fun matrix =>
        (layerCounterDegreeMatrixCoefficient cones frees plan selected.val old regimes matrix : Int) *
          layerCounterMatrixRefinedFuture cones frees layers plan selected old regimes key histogram matrix)).sum := by
  have grouped := layer_counter_degree_matrix_weighted_sum cones frees plan selected.val old regimes
    (layerCounterMatrixRefinedFuture cones frees layers plan selected old regimes key histogram)
  rw [← grouped]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cells _
  rw [layer_counter_matrix_refined_realization]

noncomputable def layerNextCounterMatrixPlainSum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) : Int :=
  ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
    (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
    layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val *
      ((layerCounterDegreeMatrixListing cones frees plan selected.val old regimes.val).elements.map (fun matrix =>
        (layerCounterDegreeMatrixCoefficient cones frees plan selected.val old regimes.val matrix : Int) *
          layerCounterMatrixPlainFuture cones frees layers plan selected old regimes.val key matrix)).sum)).sum

noncomputable def layerNextCounterMatrixRefinedSum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
    (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
    layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val *
      ((layerCounterDegreeMatrixListing cones frees plan selected.val old regimes.val).elements.map (fun matrix =>
        (layerCounterDegreeMatrixCoefficient cones frees plan selected.val old regimes.val matrix : Int) *
          layerCounterMatrixRefinedFuture cones frees layers plan selected old regimes.val key histogram matrix)).sum)).sum

theorem layer_future_plain_counter_matrix_step (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones frees layers plan selected old key =
      layerNextCounterMatrixPlainSum cones frees layers plan selected old key := by
  rw [layer_future_plain_degree_tags_step]
  unfold layerNextDegreeTagsSum layerNextCounterMatrixPlainSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro regimes _
  apply congrArg (fun value => layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val * value)
  exact layer_counter_matrix_plain_sum cones frees layers plan selected old regimes.val key

theorem layer_future_refined_counter_matrix_step (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedSignedStep cones frees layers plan selected old key histogram =
      layerNextCounterMatrixRefinedSum cones frees layers plan selected old key histogram := by
  rw [layer_future_refined_degree_tags_step]
  unfold layerNextDegreeTagsSum layerNextCounterMatrixRefinedSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro regimes _
  apply congrArg (fun value => layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val * value)
  exact layer_counter_matrix_refined_sum cones frees layers plan selected old regimes.val key histogram

/-- Exact plain successor after simultaneous class-matrix aggregation,
retaining all selections, enabled signed regimes, and raw counters. -/
theorem layer_future_plain_counter_matrix_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees (layers + 1) plan old key =
      ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
        layerNextCounterMatrixPlainSum cones frees layers plan selected old key)).sum := by
  rw [layer_future_plain_signed_successor]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact layer_future_plain_counter_matrix_step cones frees layers plan selected old key

theorem layer_future_refined_counter_matrix_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones frees (layers + 1) plan old key histogram =
      ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
        layerNextCounterMatrixRefinedSum cones frees layers plan selected old key histogram)).sum := by
  rw [layer_future_refined_signed_successor]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact layer_future_refined_counter_matrix_step cones frees layers plan selected old key histogram

end ReducibleFlow.Formal

