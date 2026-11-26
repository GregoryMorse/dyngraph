module
public import PointedEquivariantRegionTransport
public import PermutationPowers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {W : Type w} {U : Type z}

theorem pointed_region_ext {first second : PointedRegion V}
    (headers : first.fst = second.fst) (edges : first.snd.val = second.snd.val) : first = second := by
  obtain ⟨h, ⟨E, validE⟩⟩ := first
  obtain ⟨j, ⟨F, validF⟩⟩ := second
  change h = j at headers
  subst j
  change E = F at edges
  subst F
  rfl

noncomputable def transportPointedRegion (labels : LabelIso V W) (target : FiniteListing W)
    (region : PointedRegion V) : PointedRegion W :=
  ⟨labels.forward region.fst, transportStrongRootedGraph labels target rfl region.snd⟩

theorem transport_pointed_region_roundtrip (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W) (region : PointedRegion V) :
    transportPointedRegion labels.symm source (transportPointedRegion labels target region) = region :=
  pointed_region_ext (labels.left_inverse region.fst) (transported_relation_roundtrip labels region.snd.val)

theorem transport_pointed_region_injective (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W) {first second : PointedRegion V}
    (same : transportPointedRegion labels target first = transportPointedRegion labels target second) :
    first = second := by
  have backwards := congrArg (transportPointedRegion labels.symm source) same
  simpa only [transport_pointed_region_roundtrip] using backwards

theorem label_iso_ext {first second : LabelIso V W} (same : ∀ v, first.forward v = second.forward v) :
    first = second := by
  have forward : first.forward = second.forward := funext same
  have backward : first.backward = second.backward := by
    funext w
    apply label_iso_injective first
    rw [first.right_inverse, forward, second.right_inverse]
  cases first
  cases second
  cases forward
  cases backward
  rfl

theorem transport_pointed_region_identity (vertices : FiniteListing V) (region : PointedRegion V) :
    transportPointedRegion (LabelIso.identity V) vertices region = region :=
  pointed_region_ext rfl rfl

theorem transport_pointed_region_comp (first : LabelIso V W) (second : LabelIso W U)
    (middle : FiniteListing W) (target : FiniteListing U) (region : PointedRegion V) :
    transportPointedRegion second target (transportPointedRegion first middle region) =
      transportPointedRegion (first.trans second) target region :=
  pointed_region_ext rfl rfl

theorem transport_pointed_region_fixed_iff (vertices : FiniteListing V) (permutation : LabelIso V V)
    (region : PointedRegion V) :
    transportPointedRegion permutation vertices region = region ↔
      permutation.forward region.fst = region.fst ∧ PermutationInvariant permutation region.snd.val := by
  constructor
  · intro same
    have head := congrArg (fun r : PointedRegion V => r.fst) same
    have edges := congrArg (fun r : PointedRegion V => r.snd.val) same
    refine ⟨head, ?_⟩
    intro a b
    have atForward := congrFun (congrFun edges (permutation.forward a)) (permutation.forward b)
    change region.snd.val (permutation.backward (permutation.forward a))
      (permutation.backward (permutation.forward b)) = region.snd.val (permutation.forward a) (permutation.forward b)
      at atForward
    rw [permutation.left_inverse, permutation.left_inverse] at atForward
    exact Iff.of_eq atForward
  · intro invariant
    apply pointed_region_ext invariant.1
    funext a b
    apply propext
    change region.snd.val (permutation.backward a) (permutation.backward b) ↔ region.snd.val a b
    simpa only [permutation.right_inverse] using invariant.2 (permutation.backward a) (permutation.backward b)

def PointedRegionFixed (permutation : LabelIso V V) (vertices : FiniteListing V) :=
  {region : PointedRegion V // transportPointedRegion permutation vertices region = region}

def pointedRegionFixedLabels (permutation : LabelIso V V) (vertices : FiniteListing V) :
    LabelIso (PointedRegionFixed permutation vertices) (PointedEquivariantRegion permutation) where
  forward := fun region =>
    let invariant := (transport_pointed_region_fixed_iff vertices permutation region.val).mp region.property
    ⟨⟨region.val.fst, invariant.1⟩, ⟨region.val.snd, invariant.2⟩⟩
  backward := fun region => ⟨⟨region.fst.val, region.snd.val⟩,
    (transport_pointed_region_fixed_iff vertices permutation _).mpr ⟨region.fst.property, region.snd.property⟩⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => rfl

end ReducibleFlow.Formal

