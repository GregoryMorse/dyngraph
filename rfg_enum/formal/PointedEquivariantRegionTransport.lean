module
public import EquivariantRegions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem pointed_equivariant_region_ext {permutation : LabelIso V V}
    {first second : PointedEquivariantRegion permutation}
    (headers : first.fst.val = second.fst.val) (edges : first.snd.val.val = second.snd.val.val) :
    first = second := by
  obtain ⟨⟨h, fixedH⟩, ⟨⟨E, validE⟩, invariantE⟩⟩ := first
  obtain ⟨⟨j, fixedJ⟩, ⟨⟨F, validF⟩, invariantF⟩⟩ := second
  change h = j at headers
  subst j
  change E = F at edges
  subst F
  rfl

def transportPermutationFixedPoint (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (h : PermutationFixedPoint first) : PermutationFixedPoint second :=
  ⟨labels.forward h.val, (commutes h.val).symm.trans (congrArg labels.forward h.property)⟩

noncomputable def transportPointedEquivariantRegion (labels : LabelIso V W) (target : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (region : PointedEquivariantRegion first) : PointedEquivariantRegion second :=
  ⟨transportPermutationFixedPoint labels first second commutes region.fst,
    transportEquivariantRegion labels target rfl first second commutes region.snd⟩

theorem transport_pointed_equivariant_region_roundtrip (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (region : PointedEquivariantRegion first) :
    transportPointedEquivariantRegion labels.symm source second first
      (conjugate_backward_commutes labels first second commutes)
      (transportPointedEquivariantRegion labels target first second commutes region) = region :=
  pointed_equivariant_region_ext (labels.left_inverse region.fst.val)
    (transported_relation_roundtrip labels region.snd.val.val)

theorem pointed_equivariant_region_count_relabel (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) :
    finiteCardinality ⟨pointedEquivariantRegionListing source first⟩ =
      finiteCardinality ⟨pointedEquivariantRegionListing target second⟩ := by
  apply cardinality_bijection _ _ (transportPointedEquivariantRegion labels target first second commutes)
    (transportPointedEquivariantRegion labels.symm source second first
      (conjugate_backward_commutes labels first second commutes))
  · exact transport_pointed_equivariant_region_roundtrip labels source target first second commutes
  · intro region
    exact pointed_equivariant_region_ext (labels.right_inverse region.fst.val)
      (transported_relation_roundtrip labels.symm region.snd.val.val)

end ReducibleFlow.Formal

