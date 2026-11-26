module
public import LayerFreshSelectionQuotient
public import IntegerHistogramGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable local instance (frees : FiniteListing F) (plan : LayerPrefixPlan C F) :
    DecidableEq (LayerFreshSelectionClass frees plan) := Classical.typeDecidableEq _

theorem layer_fresh_selection_class_weighted_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerFreshSelectionClass frees plan → Int) :
    ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
      value (layerFreshSelectionClassTag frees plan selected))).sum =
      ((layerFreshSelectionClassListing cones frees plan).elements.map (fun classIndex =>
        (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) classIndex.val.snd : Int) *
          value classIndex)).sum := by
  have grouped := weighted_tag_grouping_integer (layerNextSelectionListing cones frees plan).elements
    (layerFreshSelectionClassListing cones frees plan) (layerFreshSelectionClassTag frees plan)
    (fun _ => (1 : Int)) value
  simp only [Int.one_mul] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro classIndex _
  exact congrArg (fun n => n * value classIndex)
    (layer_fresh_selection_class_multiplicity cones frees plan classIndex)

/-- Mathematical value on a fresh-selection key. The key retains all
cone/return choices and k_f; this is not yet a memoized implementation. -/
noncomputable def layerFreshSelectionPlainFuture (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    LayerFreshSelectionClass frees plan → Int :=
  fiberConstantIntegerValue (layerFreshSelectionClassTag frees plan)
    (fun selected => layerFuturePlainSignedStep cones frees layers plan selected old key)

noncomputable def layerFreshSelectionRefinedFuture (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    LayerFreshSelectionClass frees plan → Int :=
  fiberConstantIntegerValue (layerFreshSelectionClassTag frees plan)
    (fun selected => layerFutureRefinedSignedStep cones frees layers plan selected old key histogram)

theorem layer_fresh_selection_plain_realization (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) (selected : LayerNextSelection plan) :
    layerFreshSelectionPlainFuture cones frees layers plan old key (layerFreshSelectionClassTag frees plan selected) =
      layerFuturePlainSignedStep cones frees layers plan selected old key :=
  fiber_constant_integer_value_at _ _
    (layer_fresh_selection_class_plain_constant cones frees layers plan old idle key) selected

theorem layer_fresh_selection_refined_realization (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) (selected : LayerNextSelection plan) :
    layerFreshSelectionRefinedFuture cones frees layers plan old key histogram
      (layerFreshSelectionClassTag frees plan selected) =
      layerFutureRefinedSignedStep cones frees layers plan selected old key histogram :=
  fiber_constant_integer_value_at _ _
    (layer_fresh_selection_class_refined_constant cones frees layers plan old idle key histogram) selected

/-- The complete plain successor enumerates each feasible cone/return/
k_f key once and pays the exact binomial multiplicity. Invalid empty
layers are absent because the keys are the finite image of legal literal
selections, not an unchecked rectangular parameter range. -/
theorem layer_future_plain_fresh_selection_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees (layers + 1) plan old key =
      ((layerFreshSelectionClassListing cones frees plan).elements.map (fun classIndex =>
        (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) classIndex.val.snd : Int) *
          layerFreshSelectionPlainFuture cones frees layers plan old key classIndex)).sum := by
  rw [layer_future_plain_signed_successor]
  have grouped := layer_fresh_selection_class_weighted_sum cones frees plan
    (layerFreshSelectionPlainFuture cones frees layers plan old key)
  rw [← grouped]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact (layer_fresh_selection_plain_realization cones frees layers plan old idle key selected).symm

theorem layer_future_refined_fresh_selection_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones frees (layers + 1) plan old key histogram =
      ((layerFreshSelectionClassListing cones frees plan).elements.map (fun classIndex =>
        (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) classIndex.val.snd : Int) *
          layerFreshSelectionRefinedFuture cones frees layers plan old key histogram classIndex)).sum := by
  rw [layer_future_refined_signed_successor]
  have grouped := layer_fresh_selection_class_weighted_sum cones frees plan
    (layerFreshSelectionRefinedFuture cones frees layers plan old key histogram)
  rw [← grouped]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact (layer_fresh_selection_refined_realization cones frees layers plan old idle key histogram selected).symm

end ReducibleFlow.Formal

