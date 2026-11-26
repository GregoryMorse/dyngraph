module
public import EquivariantSourcePoolComponentFamilies
public import UnrootedPartitionListings

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def pointedComplementRootedMap {h : V} (partition : PointedPartition V h) :
    RootedPartitionMap (RootComplement h) where
  owner vertex := ⟨partition.owner vertex.val, partition.noRoot vertex.val vertex.property⟩
  idempotent vertex := Subtype.ext (partition.idempotent vertex.val)

def pointedComplementSetoid {h : V} (partition : PointedPartition V h) : Setoid (RootComplement h) :=
  rootedMapSetoid (pointedComplementRootedMap partition)

def pointedComplementRootLabels {h : V} (partition : PointedPartition V h) :
    LabelIso (PartitionRoot partition) (RootedMapRoot (pointedComplementRootedMap partition)) where
  forward c := ⟨⟨c.val, c.property.1⟩, Subtype.ext c.property.2⟩
  backward c := ⟨c.val.val, c.val.property, congrArg Subtype.val c.property⟩
  left_inverse _c := Subtype.ext rfl
  right_inverse _c := Subtype.ext (Subtype.ext rfl)

def pointedPartitionQuotientHeaderLabels {h : V} (partition : PointedPartition V h) :
    LabelIso (PartitionRoot partition) (Quotient (pointedComplementSetoid partition)) :=
  (pointedComplementRootLabels partition).trans (rootedMapRootLabels (pointedComplementRootedMap partition))

theorem pointed_complement_setoid_iff {h : V} (partition : PointedPartition V h) (a b : RootComplement h) :
    (pointedComplementSetoid partition).r a b ↔ partition.owner a.val = partition.owner b.val := by
  constructor
  · intro same
    exact congrArg Subtype.val same
  · intro same
    change (pointedComplementRootedMap partition).owner a = (pointedComplementRootedMap partition).owner b
    exact Subtype.ext same

theorem pointed_quotient_header_owner {h : V} (partition : PointedPartition V h) (vertex : RootComplement h) :
    (pointedPartitionQuotientHeaderLabels partition).forward (regionAssemblyHeaderOwner partition vertex) =
      Quotient.mk (pointedComplementSetoid partition) vertex :=
  Quotient.sound (Subtype.ext (partition.idempotent vertex.val))

theorem pointed_complement_quotient_eq_iff {h : V} (partition : PointedPartition V h) (a b : RootComplement h) :
    Quotient.mk (pointedComplementSetoid partition) a = Quotient.mk (pointedComplementSetoid partition) b ↔
      partition.owner a.val = partition.owner b.val :=
  ⟨fun same => (pointed_complement_setoid_iff partition a b).mp (Quotient.exact same),
    fun same => Quotient.sound ((pointed_complement_setoid_iff partition a b).mpr same)⟩

end ReducibleFlow.Formal

