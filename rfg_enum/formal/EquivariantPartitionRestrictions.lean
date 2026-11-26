module
public import PermutationOrbitEmbeddings

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def restrictSetPartition (partition : Setoid V) (selected : V → Prop) : Setoid {v // selected v} where
  r := fun a b => partition.r a.val b.val
  iseqv := ⟨fun a => partition.refl a.val, fun same => partition.symm same,
    fun first second => partition.trans first second⟩

def equivariantPartitionRestriction {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation) :
    EquivariantSetPartition (invariantSubsetPermutation permutation selected) :=
  ⟨restrictSetPartition partition.val selected.val, fun a b => partition.property a.val b.val⟩

def restrictedPartitionBlockEmbedding (partition : Setoid V) (selected : V → Prop) :
    Quotient (restrictSetPartition partition selected) → Quotient partition :=
  Quotient.lift (fun v => Quotient.mk partition v.val) (fun _ _ same => Quotient.sound same)

theorem restricted_partition_block_embedding_injective (partition : Setoid V) (selected : V → Prop)
    {a b : Quotient (restrictSetPartition partition selected)}
    (same : restrictedPartitionBlockEmbedding partition selected a = restrictedPartitionBlockEmbedding partition selected b) :
    a = b := by
  revert same
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      intro same
      have oldSame : Quotient.mk partition a.val = Quotient.mk partition b.val := same
      have related : partition.r a.val b.val := Quotient.exact oldSame
      exact Quotient.sound related

theorem restricted_partition_block_embedding_commutes {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (block : Quotient (restrictSetPartition partition.val selected.val)) :
    restrictedPartitionBlockEmbedding partition.val selected.val
      ((equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected)).forward block) =
        (equivariantPartitionBlockPermutation partition).forward
          (restrictedPartitionBlockEmbedding partition.val selected.val block) := by
  induction block using Quotient.inductionOn with
  | h v => rfl

theorem restricted_partition_block_orbit_iff {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (a b : Quotient (restrictSetPartition partition.val selected.val)) :
    SamePermutationOrbit (equivariantPartitionBlockPermutation partition)
      (restrictedPartitionBlockEmbedding partition.val selected.val a)
      (restrictedPartitionBlockEmbedding partition.val selected.val b) ↔
        SamePermutationOrbit
          (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected)) a b :=
  same_permutation_orbit_embedding_iff _ _ (restrictedPartitionBlockEmbedding partition.val selected.val)
    (restricted_partition_block_embedding_injective partition.val selected.val)
    (restricted_partition_block_embedding_commutes partition selected) a b

def anchorOrbitVertex {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor : V) :
    {v // partitionAnchorOrbitSupport partition anchor v} :=
  ⟨anchor, partition_anchor_orbit_contains_anchor partition anchor⟩

/-- Restricting to the canonical anchor support leaves exactly one block
orbit. This is derived from the original quotient action. -/
theorem anchor_orbit_restriction_single_orbit {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor : V)
    (block : Quotient (restrictSetPartition partition.val (partitionAnchorOrbitSupport partition anchor))) :
    SamePermutationOrbit
      (equivariantPartitionBlockPermutation
        (equivariantPartitionRestriction partition (partitionAnchorInvariantPredicate partition anchor)))
      (Quotient.mk _ (anchorOrbitVertex partition anchor)) block := by
  induction block using Quotient.inductionOn with
  | h v =>
    exact (restricted_partition_block_orbit_iff partition (partitionAnchorInvariantPredicate partition anchor) _ _).mp v.property

theorem anchor_orbit_restriction_no_lost_class {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor : V)
    (v : {v // partitionAnchorOrbitSupport partition anchor v}) {w : V}
    (same : partition.val.r v.val w) : partitionAnchorOrbitSupport partition anchor w :=
  (partition_anchor_orbit_saturated partition anchor same).mp v.property

end ReducibleFlow.Formal

