module
public import LayerFreshSelectionTransport
public import FixedMarkedSinkCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- The binomial fresh-label factor multiplies the actual signed plain
continuation, not a postulated fiber-constant compressed weight. -/
theorem layer_fresh_selection_family_plain_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (base : LayerNextSelection plan)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) :
    ((layerFreshSelectionFamilyListing cones frees plan base).elements.map (fun actual =>
      layerFuturePlainSignedStep cones frees layers plan actual.val old key)).sum =
      (Binomial (selectionSize frees.elements (LayerFreshAllowed plan))
        (layerFreshSelectedCount frees plan base.val) : Int) *
          layerFuturePlainSignedStep cones frees layers plan base old key := by
  have constant := congrArg List.sum (List.map_congr_left
    (l := (layerFreshSelectionFamilyListing cones frees plan base).elements)
    (fun actual _ => (layer_fresh_selection_plain_step cones frees layers plan base actual old idle key).symm))
  refine constant.trans ?_
  rw [finite_listing_constant_integer, layer_fresh_selection_family_count cones frees plan base, Int.mul_comm]

theorem layer_fresh_selection_family_refined_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (base : LayerNextSelection plan)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    ((layerFreshSelectionFamilyListing cones frees plan base).elements.map (fun actual =>
      layerFutureRefinedSignedStep cones frees layers plan actual.val old key histogram)).sum =
      (Binomial (selectionSize frees.elements (LayerFreshAllowed plan))
        (layerFreshSelectedCount frees plan base.val) : Int) *
          layerFutureRefinedSignedStep cones frees layers plan base old key histogram := by
  have constant := congrArg List.sum (List.map_congr_left
    (l := (layerFreshSelectionFamilyListing cones frees plan base).elements)
    (fun actual _ => (layer_fresh_selection_refined_step cones frees layers plan base actual old idle key histogram).symm))
  refine constant.trans ?_
  rw [finite_listing_constant_integer, layer_fresh_selection_family_count cones frees plan base, Int.mul_comm]

end ReducibleFlow.Formal

