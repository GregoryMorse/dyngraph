module
public import FinitePermutationPeriods

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def PartitionSingleBlockOrbit {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor : V) : Prop :=
  ∀ block : Quotient partition.val,
    SamePermutationOrbit (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val anchor) block

theorem partition_block_period_exists (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor : V) :
    ∃ length, ExactPermutationPeriod (equivariantPartitionBlockPermutation partition)
      (Quotient.mk partition.val anchor) (length + 1) := by
  obtain ⟨period, _, exactReturn⟩ := finite_permutation_exact_period (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val anchor)
  obtain ⟨length, lengthEq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt exactReturn.1)
  rw [lengthEq] at exactReturn
  exact ⟨length, exactReturn⟩

theorem partition_block_period_divides_anchor_return {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor : V) (period n : Nat)
    (exactReturn : ExactPermutationPeriod (equivariantPartitionBlockPermutation partition)
      (Quotient.mk partition.val anchor) period)
    (returns : (permutation.power n).forward anchor = anchor) : period ∣ n :=
  exact_period_divides_any_return _ _ period n exactReturn
    ((equivariant_partition_block_power partition n anchor).trans (congrArg (Quotient.mk partition.val) returns))

theorem partition_block_period_divides_occupied_return {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor v : V) (period n : Nat)
    (exactReturn : ExactPermutationPeriod (equivariantPartitionBlockPermutation partition)
      (Quotient.mk partition.val anchor) period)
    (occupied : partitionAnchorOrbitSupport partition anchor v)
    (returns : (permutation.power n).forward v = v) : period ∣ n :=
  partition_block_period_divides_anchor_return partition v period n
    ((exact_period_constant_on_orbit (equivariantPartitionBlockPermutation partition)
      (Quotient.mk partition.val anchor) (Quotient.mk partition.val v) period occupied).mp exactReturn) returns

def blockPeriodSingleOrbitPartition {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor : V) (length : Nat)
    (singleOrbit : PartitionSingleBlockOrbit partition anchor)
    (exactReturn : ExactPermutationPeriod (equivariantPartitionBlockPermutation partition)
      (Quotient.mk partition.val anchor) (length + 1)) : SingleOrbitPartition permutation length anchor :=
  ⟨partition.val, partition.property, by
    intro v
    obtain ⟨k, represented⟩ := exact_period_orbit_coordinate exactReturn (singleOrbit (Quotient.mk partition.val v))
    exact ⟨k, Quotient.exact ((equivariant_partition_block_power partition k.val anchor).symm.trans represented)⟩,
    by
      intro k j related
      apply exact_period_powers_injective _ _ (length + 1) exactReturn k j
      exact (equivariant_partition_block_power partition k.val anchor).trans
        ((Quotient.sound related).trans (equivariant_partition_block_power partition j.val anchor).symm),
    Quotient.exact ((equivariant_partition_block_power partition (length + 1) anchor).symm.trans exactReturn.2.1)⟩

def singleOrbitEquivariantPartition {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) : EquivariantSetPartition permutation :=
  ⟨partition.val, partition.property.1⟩

theorem single_orbit_partition_block_transitive {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) :
    PartitionSingleBlockOrbit (singleOrbitEquivariantPartition partition) anchor := by
  intro block
  induction block using Quotient.inductionOn with
  | h v =>
    obtain ⟨k, member⟩ := partition.property.2.1 v
    have represented :
        ((equivariantPartitionBlockPermutation (singleOrbitEquivariantPartition partition)).power k.val).forward
          (Quotient.mk partition.val anchor) = Quotient.mk partition.val v :=
      (equivariant_partition_block_power (singleOrbitEquivariantPartition partition) k.val anchor).trans (Quotient.sound member)
    exact represented ▸ label_power_in_orbit (equivariantPartitionBlockPermutation (singleOrbitEquivariantPartition partition))
      k.val (Quotient.mk partition.val anchor)

theorem single_orbit_partition_block_exact_period {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) :
    ExactPermutationPeriod (equivariantPartitionBlockPermutation (singleOrbitEquivariantPartition partition))
      (Quotient.mk partition.val anchor) (length + 1) := by
  refine ⟨Nat.zero_lt_succ length,
    (equivariant_partition_block_power (singleOrbitEquivariantPartition partition) (length + 1) anchor).trans
      (Quotient.sound partition.property.2.2.2), ?_⟩
  intro n positive before returned
  have related : partition.val.r ((permutation.power n).forward anchor) anchor :=
    Quotient.exact ((equivariant_partition_block_power (singleOrbitEquivariantPartition partition) n anchor).symm.trans returned)
  have positions := partition.property.2.2.1 ⟨n, before⟩ 0 related
  have zero : n = 0 := congrArg Fin.val positions
  omega

abbrev ExactSingleBlockOrbitPartition (permutation : LabelIso V V) (length : Nat) (anchor : V) :=
  {partition : EquivariantSetPartition permutation // PartitionSingleBlockOrbit partition anchor ∧
    ExactPermutationPeriod (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val anchor) (length + 1)}

def exactSingleBlockOrbitLabels (permutation : LabelIso V V) (length : Nat) (anchor : V) :
    LabelIso (ExactSingleBlockOrbitPartition permutation length anchor) (SingleOrbitPartition permutation length anchor) where
  forward := fun partition => blockPeriodSingleOrbitPartition partition.val anchor length partition.property.1 partition.property.2
  backward := fun partition => ⟨singleOrbitEquivariantPartition partition,
    single_orbit_partition_block_transitive partition, single_orbit_partition_block_exact_period partition⟩
  left_inverse := fun _ => Subtype.ext (Subtype.ext rfl)
  right_inverse := fun _ => Subtype.ext rfl

theorem exact_single_block_orbit_to_partition_roundtrip (permutation : LabelIso V V) (length : Nat) (anchor : V)
    (partition : ExactSingleBlockOrbitPartition permutation length anchor) :
    (exactSingleBlockOrbitLabels permutation length anchor).backward
      ((exactSingleBlockOrbitLabels permutation length anchor).forward partition) = partition :=
  (exactSingleBlockOrbitLabels permutation length anchor).left_inverse partition

theorem single_orbit_to_exact_block_partition_roundtrip (permutation : LabelIso V V) (length : Nat) (anchor : V)
    (partition : SingleOrbitPartition permutation length anchor) :
    (exactSingleBlockOrbitLabels permutation length anchor).forward
      ((exactSingleBlockOrbitLabels permutation length anchor).backward partition) = partition :=
  (exactSingleBlockOrbitLabels permutation length anchor).right_inverse partition

end ReducibleFlow.Formal

