module
public import EquivariantSourcePoolHeaderNaturality

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem pointed_partition_owner_backward_commutes {h : V} (partition : PointedPartition V h)
    (permutation : LabelIso V V)
    (commutes : ∀ vertex, partition.owner (permutation.forward vertex) = permutation.forward (partition.owner vertex))
    (vertex : V) :
    partition.owner (permutation.backward vertex) = permutation.backward (partition.owner vertex) := by
  apply label_iso_injective permutation
  rw [← commutes (permutation.backward vertex), permutation.right_inverse, permutation.right_inverse]

def pointedPartitionRootPermutation {h : V} (partition : PointedPartition V h)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (commutes : ∀ vertex, partition.owner (permutation.forward vertex) = permutation.forward (partition.owner vertex)) :
    LabelIso (PartitionRoot partition) (PartitionRoot partition) where
  forward := fun c => ⟨permutation.forward c.val,
    (fixedRootComplementPredicate permutation h fixed).property c.val |>.mp c.property.1,
    (commutes c.val).trans (congrArg permutation.forward c.property.2)⟩
  backward := fun c => ⟨permutation.backward c.val,
    (by
      intro same
      exact c.property.1 ((permutation.right_inverse c.val).symm.trans
        ((congrArg permutation.forward same).trans fixed))),
    (pointed_partition_owner_backward_commutes partition permutation commutes c.val).trans
      (congrArg permutation.backward c.property.2)⟩
  left_inverse := fun c => Subtype.ext (permutation.left_inverse c.val)
  right_inverse := fun c => Subtype.ext (permutation.right_inverse c.val)

def pointedPartitionFiberStep {h : V} (partition : PointedPartition V h)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (commutes : ∀ vertex, partition.owner (permutation.forward vertex) = permutation.forward (partition.owner vertex))
    (c : PartitionRoot partition) :
    LabelIso (PartitionFiber partition c)
      (PartitionFiber partition ((pointedPartitionRootPermutation partition permutation fixed commutes).forward c)) where
  forward := fun v => ⟨permutation.forward v.val,
    (commutes v.val).trans (congrArg permutation.forward v.property)⟩
  backward := fun v => ⟨permutation.backward v.val,
    (pointed_partition_owner_backward_commutes partition permutation commutes v.val).trans
      ((congrArg permutation.backward v.property).trans (permutation.left_inverse c.val))⟩
  left_inverse := fun v => Subtype.ext (permutation.left_inverse v.val)
  right_inverse := fun v => Subtype.ext (permutation.right_inverse v.val)

theorem pointed_partition_fiber_step_root {h : V} (partition : PointedPartition V h)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (commutes : ∀ vertex, partition.owner (permutation.forward vertex) = permutation.forward (partition.owner vertex))
    (c : PartitionRoot partition) :
    (pointedPartitionFiberStep partition permutation fixed commutes c).forward (partitionFiberRoot partition c) =
      partitionFiberRoot partition ((pointedPartitionRootPermutation partition permutation fixed commutes).forward c) :=
  Subtype.ext rfl

theorem pointed_partition_header_owner_commutes {h : V} (partition : PointedPartition V h)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (commutes : ∀ vertex, partition.owner (permutation.forward vertex) = permutation.forward (partition.owner vertex))
    (tail : RootComplement h) :
    (pointedPartitionRootPermutation partition permutation fixed commutes).forward (regionAssemblyHeaderOwner partition tail) =
      regionAssemblyHeaderOwner partition ((fixedRootComplementPermutation permutation h fixed).forward tail) :=
  Subtype.ext (commutes tail.val).symm

end ReducibleFlow.Formal

