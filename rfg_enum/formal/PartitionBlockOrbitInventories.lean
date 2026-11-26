module
public import PermutationOrbitInventories
public import EquivariantAnchorOrbitSplitting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w} {V : Type u}

def disjointSumQuotientDecode (left : Setoid A) (right : Setoid B) :
    Quotient (disjointSumSetPartition left right) → Sum (Quotient left) (Quotient right) :=
  Quotient.lift (fun v => match v with
    | .inl a => .inl (Quotient.mk left a)
    | .inr b => .inr (Quotient.mk right b)) (by
      intro a b same
      cases a <;> cases b <;> first
        | exact congrArg Sum.inl (Quotient.sound same)
        | exact congrArg Sum.inr (Quotient.sound same)
        | exact False.elim same)

def disjointSumQuotientLabels (left : Setoid A) (right : Setoid B) :
    LabelIso (Sum (Quotient left) (Quotient right)) (Quotient (disjointSumSetPartition left right)) where
  forward v := match v with
    | .inl block => Quotient.lift (fun a => Quotient.mk _ (Sum.inl a)) (fun _ _ same => Quotient.sound same) block
    | .inr block => Quotient.lift (fun b => Quotient.mk _ (Sum.inr b)) (fun _ _ same => Quotient.sound same) block
  backward := disjointSumQuotientDecode left right
  left_inverse := by
    intro v
    cases v with
    | inl block => induction block using Quotient.inductionOn with | h a => rfl
    | inr block => induction block using Quotient.inductionOn with | h b => rfl
  right_inverse := by
    intro block
    induction block using Quotient.inductionOn with
    | h v => cases v <;> rfl

noncomputable def joinedPartitionBlockLabels (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) :
    LabelIso (Sum (Quotient left.val) (Quotient right.val))
      (Quotient (joinEquivariantPartitions permutation selected left right).val) :=
  (disjointSumQuotientLabels left.val right.val).trans
    (unrootedQuotientLabels (predicateLabelIso selected.val).symm (disjointSumSetPartition left.val right.val))

theorem joined_partition_blocks_commute (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
    (block : Sum (Quotient left.val) (Quotient right.val)) :
    (joinedPartitionBlockLabels permutation selected left right).forward
      (((equivariantPartitionBlockPermutation left).sum (equivariantPartitionBlockPermutation right)).forward block) =
      (equivariantPartitionBlockPermutation (joinEquivariantPartitions permutation selected left right)).forward
        ((joinedPartitionBlockLabels permutation selected left right).forward block) := by
  cases block with
  | inl block => induction block using Quotient.inductionOn with | h a => rfl
  | inr block => induction block using Quotient.inductionOn with | h b => rfl

noncomputable def PartitionBlockOrbitInventory (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) : Nat → Nat :=
  PermutationOrbitInventory (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)

theorem joined_partition_block_orbit_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) (length : Nat) :
    PartitionBlockOrbitInventory vertices (joinEquivariantPartitions permutation selected left right) length =
      PartitionBlockOrbitInventory (subtypeListing vertices selected.val) left length +
      PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v)) right length := by
  let leftBlocks := quotientListing (subtypeListing vertices selected.val) left.val
  let rightBlocks := quotientListing (subtypeListing vertices (fun v => ¬ selected.val v)) right.val
  have transported := permutation_orbit_inventory_relabel (sumListing leftBlocks rightBlocks)
    (quotientListing vertices (joinEquivariantPartitions permutation selected left right).val)
    (joinedPartitionBlockLabels permutation selected left right)
    ((equivariantPartitionBlockPermutation left).sum (equivariantPartitionBlockPermutation right))
    (equivariantPartitionBlockPermutation (joinEquivariantPartitions permutation selected left right))
    (joined_partition_blocks_commute permutation selected left right)
  exact (congrFun transported.symm length).trans
    (sum_permutation_orbit_inventory leftBlocks rightBlocks
      (equivariantPartitionBlockPermutation left) (equivariantPartitionBlockPermutation right) length)

theorem partition_block_orbit_inventory_zero (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) : PartitionBlockOrbitInventory vertices partition 0 = 0 :=
  permutation_orbit_inventory_zero (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)

end ReducibleFlow.Formal

