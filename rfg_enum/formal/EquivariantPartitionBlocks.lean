module
public import EquivariantHeaderSourceRecurrence
public import UnrootedPartitionListings

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EquivariantSetPartition (permutation : LabelIso V V) :=
  {partition : Setoid V // ∀ a b,
    partition.r a b ↔ partition.r (permutation.forward a) (permutation.forward b)}

theorem equivariant_partition_backward_iff {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (a b : V) :
    partition.val.r (permutation.backward a) (permutation.backward b) ↔ partition.val.r a b := by
  have same := partition.property (permutation.backward a) (permutation.backward b)
  rw [permutation.right_inverse, permutation.right_inverse] at same
  exact same

def equivariantPartitionBlockPermutation {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) :
    LabelIso (Quotient partition.val) (Quotient partition.val) where
  forward := Quotient.lift (fun v => Quotient.mk partition.val (permutation.forward v))
    (fun a b same => Quotient.sound ((partition.property a b).mp same))
  backward := Quotient.lift (fun v => Quotient.mk partition.val (permutation.backward v))
    (fun a b same => Quotient.sound ((equivariant_partition_backward_iff partition a b).mpr same))
  left_inverse := by
    intro block
    induction block using Quotient.inductionOn with
    | h v => exact congrArg (Quotient.mk partition.val) (permutation.left_inverse v)
  right_inverse := by
    intro block
    induction block using Quotient.inductionOn with
    | h v => exact congrArg (Quotient.mk partition.val) (permutation.right_inverse v)

theorem equivariant_partition_block_forward {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (v : V) :
    (equivariantPartitionBlockPermutation partition).forward (Quotient.mk partition.val v) =
      Quotient.mk partition.val (permutation.forward v) := rfl

theorem equivariant_partition_block_power {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (n : Nat) (v : V) :
    ((equivariantPartitionBlockPermutation partition).power n).forward (Quotient.mk partition.val v) =
      Quotient.mk partition.val ((permutation.power n).forward v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [label_power_succ_apply, ih, equivariant_partition_block_forward, label_power_succ_apply]

theorem same_permutation_orbit_right_forward_iff (permutation : LabelIso V V) (a b : V) :
    SamePermutationOrbit permutation a (permutation.forward b) ↔ SamePermutationOrbit permutation a b := by
  rw [← permutation_orbit_eq_iff, permutation_orbit_forward, permutation_orbit_eq_iff]

def partitionAnchorOrbitSupport {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor v : V) : Prop :=
  SamePermutationOrbit (equivariantPartitionBlockPermutation partition)
    (Quotient.mk partition.val anchor) (Quotient.mk partition.val v)

theorem partition_anchor_orbit_contains_anchor {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor : V) :
    partitionAnchorOrbitSupport partition anchor anchor := Reach.refl

theorem partition_anchor_orbit_saturated {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor : V) {a b : V}
    (same : partition.val.r a b) :
    partitionAnchorOrbitSupport partition anchor a ↔ partitionAnchorOrbitSupport partition anchor b :=
  Iff.of_eq (congrArg (fun block => SamePermutationOrbit (equivariantPartitionBlockPermutation partition)
    (Quotient.mk partition.val anchor) block) (Quotient.sound same))

theorem partition_anchor_orbit_invariant {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor v : V) :
    partitionAnchorOrbitSupport partition anchor v ↔
      partitionAnchorOrbitSupport partition anchor (permutation.forward v) :=
  (same_permutation_orbit_right_forward_iff (equivariantPartitionBlockPermutation partition)
    (Quotient.mk partition.val anchor) (Quotient.mk partition.val v)).symm

def partitionAnchorInvariantPredicate {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor : V) : InvariantPredicate permutation :=
  ⟨partitionAnchorOrbitSupport partition anchor, partition_anchor_orbit_invariant partition anchor⟩

theorem partition_anchor_orbit_contains_anchor_cycle {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (anchor : V) {v : V}
    (same : SamePermutationOrbit permutation anchor v) : partitionAnchorOrbitSupport partition anchor v := by
  induction same with
  | refl => exact partition_anchor_orbit_contains_anchor partition anchor
  | @tail a b _ step ih =>
    rcases step with next | previous
    · exact next ▸ (partition_anchor_orbit_invariant partition anchor a).mp ih
    · exact (partition_anchor_orbit_invariant partition anchor b).mpr (previous ▸ ih)

noncomputable def equivariantSetPartitionListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (EquivariantSetPartition permutation) :=
  subtypeListing (unrootedPartitionListing vertices) _

noncomputable def equivariantPartitionBlockOrbitListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    FiniteListing (PermutationOrbit (equivariantPartitionBlockPermutation partition)) :=
  quotientListing (quotientListing vertices partition.val)
    (permutationOrbitSetoid (equivariantPartitionBlockPermutation partition))

end ReducibleFlow.Formal

