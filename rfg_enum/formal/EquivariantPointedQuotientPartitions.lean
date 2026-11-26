module
public import PointedComplementQuotientLabels
public import EquivariantPartitionRegionFamilies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def equivariantPointedComplementPartition {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h) :
    EquivariantSetPartition (fixedRootComplementPermutation permutation h fixed) :=
  ⟨pointedComplementSetoid partition.val, fun a b =>
    ⟨fun same => (pointed_complement_setoid_iff partition.val _ _).mpr
      ((partition.property a.val).trans
        ((congrArg permutation.forward ((pointed_complement_setoid_iff partition.val a b).mp same)).trans
          (partition.property b.val).symm)),
      fun same => (pointed_complement_setoid_iff partition.val a b).mpr
        (label_iso_injective permutation ((partition.property a.val).symm.trans
          (((pointed_complement_setoid_iff partition.val _ _).mp same).trans (partition.property b.val))))⟩⟩

theorem equivariant_pointed_quotient_header_commutes {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h)
    (c : PartitionRoot partition.val) :
    (pointedPartitionQuotientHeaderLabels partition.val).forward
      ((pointedPartitionRootPermutation partition.val permutation fixed partition.property).forward c) =
      (equivariantPartitionBlockPermutation (equivariantPointedComplementPartition permutation fixed partition)).forward
        ((pointedPartitionQuotientHeaderLabels partition.val).forward c) := rfl

def equivariantPointedQuotientHeaderOrbitLabels {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h) :
    LabelIso (PermutationOrbit (pointedPartitionRootPermutation partition.val permutation fixed partition.property))
      (PermutationOrbit (equivariantPartitionBlockPermutation (equivariantPointedComplementPartition permutation fixed partition))) :=
  equivariantOrbitLabels (pointedPartitionQuotientHeaderLabels partition.val)
    (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
    (equivariantPartitionBlockPermutation (equivariantPointedComplementPartition permutation fixed partition))
    (equivariant_pointed_quotient_header_commutes permutation fixed partition)

theorem equivariant_pointed_quotient_header_orbit_count {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h) :
    finiteCardinality ⟨quotientListing (partitionRootListing vertices partition.val)
      (permutationOrbitSetoid (pointedPartitionRootPermutation partition.val permutation fixed partition.property))⟩ =
      finiteCardinality ⟨equivariantPartitionBlockOrbitListing (subtypeListing vertices (fun v => v ≠ h))
        (equivariantPointedComplementPartition permutation fixed partition)⟩ := by
  let labels := equivariantPointedQuotientHeaderOrbitLabels permutation fixed partition
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem equivariant_pointed_quotient_header_orbit_length {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h)
    (orbit : PermutationOrbit (pointedPartitionRootPermutation partition.val permutation fixed partition.property)) :
    PermutationOrbitLength (partitionRootListing vertices partition.val)
      (pointedPartitionRootPermutation partition.val permutation fixed partition.property) orbit =
      PermutationOrbitLength (quotientListing (subtypeListing vertices (fun v => v ≠ h))
        (pointedComplementSetoid partition.val))
        (equivariantPartitionBlockPermutation (equivariantPointedComplementPartition permutation fixed partition))
        ((equivariantPointedQuotientHeaderOrbitLabels permutation fixed partition).forward orbit) :=
  equivariant_orbit_length_preserved (partitionRootListing vertices partition.val)
    (quotientListing (subtypeListing vertices (fun v => v ≠ h)) (pointedComplementSetoid partition.val))
    (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
    (equivariantPartitionBlockPermutation (equivariantPointedComplementPartition permutation fixed partition))
    (pointedPartitionQuotientHeaderLabels partition.val).forward
    (fun same => label_iso_injective (pointedPartitionQuotientHeaderLabels partition.val) same)
    (equivariant_pointed_quotient_header_commutes permutation fixed partition) orbit

end ReducibleFlow.Formal

