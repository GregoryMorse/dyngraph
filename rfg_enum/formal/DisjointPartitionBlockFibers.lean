module
public import SignedColoredSourceSumPartitions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

def disjointLeftBlockFiberForward (left : Setoid A) (right : Setoid B) (C : Quotient left)
    (vertex : ElectionPartitionFiber (disjointSumSetPartition left right)
      ((disjointSumQuotientLabels left right).forward (.inl C))) : ElectionPartitionFiber left C := by
  rcases vertex with ⟨vertex, owner⟩
  have decoded := (congrArg (disjointSumQuotientLabels left right).backward owner).trans
    ((disjointSumQuotientLabels left right).left_inverse (.inl C))
  cases vertex with
  | inl a => exact ⟨a, Sum.inl.inj decoded⟩
  | inr b => cases decoded

def disjointLeftBlockFiberBackward (left : Setoid A) (right : Setoid B) (C : Quotient left)
    (vertex : ElectionPartitionFiber left C) : ElectionPartitionFiber (disjointSumSetPartition left right)
      ((disjointSumQuotientLabels left right).forward (.inl C)) :=
  ⟨.inl vertex.val, congrArg (fun D => (disjointSumQuotientLabels left right).forward (.inl D)) vertex.property⟩

def disjointLeftBlockFiberLabels (left : Setoid A) (right : Setoid B) (C : Quotient left) :
    LabelIso (ElectionPartitionFiber (disjointSumSetPartition left right)
      ((disjointSumQuotientLabels left right).forward (.inl C))) (ElectionPartitionFiber left C) where
  forward := disjointLeftBlockFiberForward left right C
  backward := disjointLeftBlockFiberBackward left right C
  left_inverse := by
    rintro ⟨vertex, owner⟩
    have decoded := (congrArg (disjointSumQuotientLabels left right).backward owner).trans
      ((disjointSumQuotientLabels left right).left_inverse (.inl C))
    cases vertex with
    | inl a => exact Subtype.ext rfl
    | inr b => cases decoded
  right_inverse := fun vertex => Subtype.ext rfl

def disjointRightBlockFiberForward (left : Setoid A) (right : Setoid B) (C : Quotient right)
    (vertex : ElectionPartitionFiber (disjointSumSetPartition left right)
      ((disjointSumQuotientLabels left right).forward (.inr C))) : ElectionPartitionFiber right C := by
  rcases vertex with ⟨vertex, owner⟩
  have decoded := (congrArg (disjointSumQuotientLabels left right).backward owner).trans
    ((disjointSumQuotientLabels left right).left_inverse (.inr C))
  cases vertex with
  | inl a => cases decoded
  | inr b => exact ⟨b, Sum.inr.inj decoded⟩

def disjointRightBlockFiberBackward (left : Setoid A) (right : Setoid B) (C : Quotient right)
    (vertex : ElectionPartitionFiber right C) : ElectionPartitionFiber (disjointSumSetPartition left right)
      ((disjointSumQuotientLabels left right).forward (.inr C)) :=
  ⟨.inr vertex.val, congrArg (fun D => (disjointSumQuotientLabels left right).forward (.inr D)) vertex.property⟩

def disjointRightBlockFiberLabels (left : Setoid A) (right : Setoid B) (C : Quotient right) :
    LabelIso (ElectionPartitionFiber (disjointSumSetPartition left right)
      ((disjointSumQuotientLabels left right).forward (.inr C))) (ElectionPartitionFiber right C) where
  forward := disjointRightBlockFiberForward left right C
  backward := disjointRightBlockFiberBackward left right C
  left_inverse := by
    rintro ⟨vertex, owner⟩
    have decoded := (congrArg (disjointSumQuotientLabels left right).backward owner).trans
      ((disjointSumQuotientLabels left right).left_inverse (.inr C))
    cases vertex with
    | inl a => cases decoded
    | inr b => exact Subtype.ext rfl
  right_inverse := fun vertex => Subtype.ext rfl

theorem disjoint_left_partition_block_size (first : FiniteListing A) (second : FiniteListing B)
    (left : Setoid A) (right : Setoid B) (C : Quotient left) :
    (partitionBlockListing (sumListing first second) (disjointSumSetPartition left right)
      ((disjointSumQuotientLabels left right).forward (.inl C))).elements.length =
        (partitionBlockListing first left C).elements.length := by
  let source := partitionBlockListing (sumListing first second) (disjointSumSetPartition left right)
    ((disjointSumQuotientLabels left right).forward (.inl C))
  let target := partitionBlockListing first left C
  let labels := disjointLeftBlockFiberLabels left right C
  have counted := cardinality_bijection ⟨source⟩ ⟨target⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing ⟨source⟩ source, cardinality_from_listing ⟨target⟩ target] at counted
  exact counted

theorem disjoint_right_partition_block_size (first : FiniteListing A) (second : FiniteListing B)
    (left : Setoid A) (right : Setoid B) (C : Quotient right) :
    (partitionBlockListing (sumListing first second) (disjointSumSetPartition left right)
      ((disjointSumQuotientLabels left right).forward (.inr C))).elements.length =
        (partitionBlockListing second right C).elements.length := by
  let source := partitionBlockListing (sumListing first second) (disjointSumSetPartition left right)
    ((disjointSumQuotientLabels left right).forward (.inr C))
  let target := partitionBlockListing second right C
  let labels := disjointRightBlockFiberLabels left right C
  have counted := cardinality_bijection ⟨source⟩ ⟨target⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing ⟨source⟩ source, cardinality_from_listing ⟨target⟩ target] at counted
  exact counted

end ReducibleFlow.Formal

