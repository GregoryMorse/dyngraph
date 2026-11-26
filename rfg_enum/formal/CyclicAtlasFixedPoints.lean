module
public import NumericUnitCycleRemoval
public import CycleLengthHistogramInventories

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {I : Type u}

theorem cyclic_atlas_fixed_iff_unit (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (vertex : CyclicAtlasVertex sizes) :
    (cyclicAtlasPermutation sizes positive).forward vertex = vertex ↔ sizes vertex.fst = 1 := by
  have fixed := cyclic_power_fixed_iff (sizes vertex.fst) (positive vertex.fst) 1 vertex.snd
  constructor
  · intro same
    have values := congrArg (fun next : CyclicAtlasVertex sizes => next.snd.val) same
    have finSame : ((cyclicPermutation (sizes vertex.fst) (positive vertex.fst)).power 1).forward vertex.snd =
        vertex.snd := Fin.ext values
    have modulus := fixed.mp finSame
    by_cases unit : sizes vertex.fst = 1
    · exact unit
    · have bigger : 1 < sizes vertex.fst := by have present := positive vertex.fst; omega
      rw [Nat.mod_eq_of_lt bigger] at modulus
      omega
  · intro unit
    exact congrArg (Sigma.mk vertex.fst) (fixed.mpr (by rw [unit]))

def cyclicAtlasFixedCycleLabels (sizes : I → Nat) (positive : ∀ index, 0 < sizes index) :
    LabelIso (PermutationFixedPoint (cyclicAtlasPermutation sizes positive)) {index : I // sizes index = 1} where
  forward vertex := ⟨vertex.val.fst, (cyclic_atlas_fixed_iff_unit sizes positive vertex.val).mp vertex.property⟩
  backward index := ⟨⟨index.val, ⟨0, positive index.val⟩⟩,
    (cyclic_atlas_fixed_iff_unit sizes positive _).mpr index.property⟩
  left_inverse := by
    intro vertex
    apply Subtype.ext
    change Sigma.mk vertex.val.fst (⟨0, _⟩ : Fin (sizes vertex.val.fst)) =
      (Sigma.mk vertex.val.fst vertex.val.snd : CyclicAtlasVertex sizes)
    apply congrArg (Sigma.mk vertex.val.fst)
    apply Fin.ext
    have unit := (cyclic_atlas_fixed_iff_unit sizes positive vertex.val).mp vertex.property
    have small : vertex.val.snd.val < 1 := Nat.lt_of_lt_of_eq vertex.val.snd.isLt unit
    change 0 = vertex.val.snd.val
    omega
  right_inverse := fun _ => rfl

theorem cyclic_atlas_fixed_point_count (cycles : FiniteListing I) (sizes : I → Nat)
    (positive : ∀ index, 0 < sizes index) :
    (permutationFixedPointListing (cyclicAtlasVertexListing cycles sizes)
        (cyclicAtlasPermutation sizes positive)).elements.length =
      (subtypeListing cycles (fun index => sizes index = 1)).elements.length := by
  let labels := cyclicAtlasFixedCycleLabels sizes positive
  exact bijection_listing_length
    (permutationFixedPointListing (cyclicAtlasVertexListing cycles sizes) (cyclicAtlasPermutation sizes positive))
    (subtypeListing cycles (fun index => sizes index = 1))
    labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem cyclic_atlas_fixed_point_inventory (cycles : FiniteListing I) (sizes : I → Nat)
    (positive : ∀ index, 0 < sizes index) :
    (permutationFixedPointListing (cyclicAtlasVertexListing cycles sizes)
        (cyclicAtlasPermutation sizes positive)).elements.length = CycleIndexLengthInventory cycles sizes 1 := by
  have indicator := sum_map_indicator_filter cycles.elements sizes 1 1
  rw [Nat.mul_one] at indicator
  exact (cyclic_atlas_fixed_point_count cycles sizes positive).trans
    ((subtypeListing_length cycles (fun index => sizes index = 1)).trans indicator.symm)

def permutationFixedPointRelabelLabels {V W : Type u} (labels : LabelIso V W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex)) :
    LabelIso (PermutationFixedPoint first) (PermutationFixedPoint second) where
  forward := transportPermutationFixedPoint labels first second commutes
  backward := transportPermutationFixedPoint labels.symm second first
    (conjugate_backward_commutes labels first second commutes)
  left_inverse vertex := Subtype.ext (labels.left_inverse vertex.val)
  right_inverse vertex := Subtype.ext (labels.right_inverse vertex.val)

theorem permutation_fixed_point_inventory {V : Type u} (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (permutationFixedPointListing vertices permutation).elements.length = PermutationOrbitInventory vertices permutation 1 := by
  let cycles := permutationOrbitListing vertices permutation
  let sizes := finiteOrbitPeriod vertices permutation
  let positive := finite_orbit_period_positive vertices permutation
  let atlas := finitePermutationCycleAtlas vertices permutation
  let labels := permutationFixedPointRelabelLabels atlas.labels permutation (cyclicAtlasPermutation sizes positive) atlas.commutes
  have count := bijection_listing_length (permutationFixedPointListing vertices permutation)
    (permutationFixedPointListing (cyclicAtlasVertexListing cycles sizes) (cyclicAtlasPermutation sizes positive))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact count.trans ((cyclic_atlas_fixed_point_inventory cycles sizes positive).trans
    (congrFun (permutation_orbit_inventory_atlas vertices cycles permutation sizes positive atlas) 1).symm)

end ReducibleFlow.Formal

