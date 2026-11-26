module
public import RestrictedPartitionRegionTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {I : Type u} {J : Type w} {V : Type z}

def fiberEqualityLabels (fiber : I → Type z) {a b : I} (same : a = b) : LabelIso (fiber a) (fiber b) where
  forward x := same ▸ x
  backward x := same.symm ▸ x
  left_inverse := by cases same; intro x; rfl
  right_inverse := by cases same; intro x; rfl

theorem predicate_fiber_equality_value (predicate : V → I → Prop) {a b : I} (same : a = b)
    (v : {v // predicate v a}) :
    ((fiberEqualityLabels (fun i => {v // predicate v i}) same).forward v).val = v.val := by
  cases same
  rfl

theorem transport_pointed_region_fiber_equality (fiber : I → Type z) (listings : ∀ i, FiniteListing (fiber i))
    {a b : I} (same : a = b) (region : PointedRegion (fiber a)) :
    transportPointedRegion (fiberEqualityLabels fiber same) (listings b) region = same ▸ region := by
  cases same
  exact transport_pointed_region_identity (listings a) region

theorem pointed_region_reindex_steps_commute (indices : LabelIso I J)
    (first : LabelIso I I) (second : LabelIso J J)
    (commutes : ∀ i, indices.forward (first.forward i) = second.forward (indices.forward i))
    (source : I → Type z) (destination : J → Type z)
    (sourceListings : ∀ i, FiniteListing (source i))
    (destinationListings : ∀ j, FiniteListing (destination j))
    (sourceStep : ∀ i, LabelIso (source i) (source (first.forward i)))
    (destinationStep : ∀ j, LabelIso (destination j) (destination (second.forward j)))
    (labels : ∀ i, LabelIso (source i) (destination (indices.forward i)))
    (naturality : ∀ i, ((labels i).trans (destinationStep (indices.forward i))).trans
        (fiberEqualityLabels destination (commutes i).symm) =
      (sourceStep i).trans (labels (first.forward i)))
    (i : I) (region : PointedRegion (source i)) :
    reindexedSectionStep indices first second commutes
      (fun j => PointedRegion (destination j))
      (fun j => transportPointedRegion (destinationStep j) (destinationListings (second.forward j))) i
      (transportPointedRegion (labels i) (destinationListings (indices.forward i)) region) =
    transportPointedRegion (labels (first.forward i)) (destinationListings (indices.forward (first.forward i)))
      (transportPointedRegion (sourceStep i) (sourceListings (first.forward i)) region) := by
  change (commutes i).symm ▸
    transportPointedRegion (destinationStep (indices.forward i))
      (destinationListings (second.forward (indices.forward i)))
      (transportPointedRegion (labels i) (destinationListings (indices.forward i)) region) = _
  rw [← transport_pointed_region_fiber_equality destination destinationListings (commutes i).symm,
    transport_pointed_region_comp, transport_pointed_region_comp]
  change transportPointedRegion
    (((labels i).trans (destinationStep (indices.forward i))).trans
      (fiberEqualityLabels destination (commutes i).symm)) _ region = _
  rw [naturality, ← transport_pointed_region_comp]

end ReducibleFlow.Formal

