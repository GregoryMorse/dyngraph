module
public import EquivariantSingleOrbitRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem partition_single_block_orbit_change_anchor {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (first second : V)
    (single : PartitionSingleBlockOrbit partition first) : PartitionSingleBlockOrbit partition second := by
  intro block
  exact same_permutation_orbit_trans (same_permutation_orbit_symm (single (Quotient.mk partition.val second))) (single block)

theorem single_block_orbit_period_change_anchor {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (first second : V) (period : Nat)
    (single : PartitionSingleBlockOrbit partition first)
    (exactReturn : ExactPermutationPeriod (equivariantPartitionBlockPermutation partition)
      (Quotient.mk partition.val first) period) :
    ExactPermutationPeriod (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val second) period :=
  (exact_period_constant_on_orbit (equivariantPartitionBlockPermutation partition)
    (Quotient.mk partition.val first) (Quotient.mk partition.val second) period
    (single (Quotient.mk partition.val second))).mp exactReturn

def exactSingleBlockOrbitAnchorLabels (permutation : LabelIso V V) (length : Nat) (first second : V) :
    LabelIso (ExactSingleBlockOrbitPartition permutation length first) (ExactSingleBlockOrbitPartition permutation length second) where
  forward partition := ⟨partition.val,
    partition_single_block_orbit_change_anchor partition.val first second partition.property.1,
    single_block_orbit_period_change_anchor partition.val first second (length + 1) partition.property.1 partition.property.2⟩
  backward partition := ⟨partition.val,
    partition_single_block_orbit_change_anchor partition.val second first partition.property.1,
    single_block_orbit_period_change_anchor partition.val second first (length + 1) partition.property.1 partition.property.2⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

/-- The anchor chooses a unique phase chart, not a different counted
family. Transitivity of the block action preserves its exact period. -/
theorem exact_single_orbit_number_anchor_independent (vertices : FiniteListing V) (permutation : LabelIso V V)
    (length : Nat) (first second : V) :
    ExactSingleOrbitDecoratedNumber vertices permutation length first = ExactSingleOrbitDecoratedNumber vertices permutation length second := by
  have counted := weighted_sum_relabel (exactSingleBlockOrbitListing vertices permutation length first)
    (exactSingleBlockOrbitListing vertices permutation length second)
    (exactSingleBlockOrbitAnchorLabels permutation length first second)
    (fun partition => EquivariantPartitionRegionNumber vertices partition.val)
    (fun partition => EquivariantPartitionRegionNumber vertices partition.val) (fun _ => rfl)
  exact (exact_single_orbit_decorated_number_sum vertices permutation length first).trans
    (counted.trans (exact_single_orbit_decorated_number_sum vertices permutation length second).symm)

theorem exact_single_orbit_number_normalized_formula {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) (anchor : V) :
    ExactSingleOrbitDecoratedNumber vertices permutation length anchor =
      (length + 1) ^ slots * finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing sizes)
        (returnCyclePermutation sizes)⟩ :=
  (exact_single_orbit_number_anchor_independent vertices permutation length anchor
    (atlas.labels.backward (orbitCycleOrigin length sizes 0))).trans
    (exact_single_orbit_number_cycle_formula vertices permutation length sizes atlas)

end ReducibleFlow.Formal

