module
public import StrongSetOrbitProducts

@[expose] public section

/-! Actual physical charts for each canonical block orbit. Ordinary steps
move by sigma; the final step applies sigma to the full orbit length. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def strongSetBlockPower {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (n : Nat) (C : Quotient partition.val) :
    LabelIso (PartitionBlock partition.val C)
      (PartitionBlock partition.val (((equivariantPartitionBlockPermutation partition).power n).forward C)) where
  forward v := ⟨(permutation.power n).forward v.val,
    (equivariant_partition_block_power partition n v.val).symm.trans
      (congrArg ((equivariantPartitionBlockPermutation partition).power n).forward v.property)⟩
  backward v := ⟨(permutation.power n).backward v.val, by
    have same := equivariant_partition_block_power partition n ((permutation.power n).backward v.val)
    rw [(permutation.power n).right_inverse] at same
    have back := congrArg ((equivariantPartitionBlockPermutation partition).power n).backward
      (same.trans v.property)
    exact ((equivariantPartitionBlockPermutation partition).power n).left_inverse _ |>.symm.trans
      (back.trans (((equivariantPartitionBlockPermutation partition).power n).left_inverse C))⟩
  left_inverse v := Subtype.ext ((permutation.power n).left_inverse v.val)
  right_inverse v := Subtype.ext ((permutation.power n).right_inverse v.val)

noncomputable def strongSetOrbitBase {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) :=
  permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit

noncomputable def strongSetOrbitChart (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) (k : Fin (StrongSetBlockCyclePeriod vertices partition orbit)) :
    LabelIso (PartitionBlock partition.val (strongSetOrbitBase partition orbit))
      (PartitionBlock partition.val ((strongSetBlockCycleLabels vertices partition).forward ⟨orbit, k⟩)) :=
  strongSetBlockPower partition k.val (strongSetOrbitBase partition orbit)

noncomputable def strongSetOrbitPhysicalStep (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) (k : Fin (StrongSetBlockCyclePeriod vertices partition orbit)) :
    LabelIso (PartitionBlock partition.val ((strongSetBlockCycleLabels vertices partition).forward ⟨orbit, k⟩))
      (PartitionBlock partition.val ((strongSetBlockCycleLabels vertices partition).forward
        ⟨orbit, (cyclicPermutation (StrongSetBlockCyclePeriod vertices partition orbit)
          (finite_orbit_period_positive (quotientListing vertices partition.val)
            (equivariantPartitionBlockPermutation partition) orbit)).forward k⟩)) :=
  (equivariantPartitionFiberStep partition ((strongSetBlockCycleLabels vertices partition).forward ⟨orbit, k⟩)).trans
    (fiberEqualityLabels (PartitionBlock partition.val)
      (finite_orbit_coordinates_vertex_commutes (quotientListing vertices partition.val)
        (equivariantPartitionBlockPermutation partition) ⟨orbit, k⟩).symm)

noncomputable def strongSetOrbitReturn (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) :
    LabelIso (PartitionBlock partition.val (strongSetOrbitBase partition orbit))
      (PartitionBlock partition.val (strongSetOrbitBase partition orbit)) :=
  (strongSetBlockPower partition (StrongSetBlockCyclePeriod vertices partition orbit) (strongSetOrbitBase partition orbit)).trans
    (fiberEqualityLabels (PartitionBlock partition.val)
      (finite_orbit_period_exact (quotientListing vertices partition.val)
        (equivariantPartitionBlockPermutation partition) orbit).2.1)

theorem strong_set_orbit_chart_value (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) (k : Fin (StrongSetBlockCyclePeriod vertices partition orbit))
    (v : PartitionBlock partition.val (strongSetOrbitBase partition orbit)) :
    ((strongSetOrbitChart vertices partition orbit k).forward v).val = (permutation.power k.val).forward v.val := rfl

theorem strong_set_orbit_step_value (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) (k : Fin (StrongSetBlockCyclePeriod vertices partition orbit))
    (v : PartitionBlock partition.val ((strongSetBlockCycleLabels vertices partition).forward ⟨orbit, k⟩)) :
    ((strongSetOrbitPhysicalStep vertices partition orbit k).forward v).val = permutation.forward v.val :=
  predicate_fiber_equality_value (fun v C => Quotient.mk partition.val v = C) _ _

theorem strong_set_orbit_return_value (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) (v : PartitionBlock partition.val (strongSetOrbitBase partition orbit)) :
    ((strongSetOrbitReturn vertices partition orbit).forward v).val =
      (permutation.power (StrongSetBlockCyclePeriod vertices partition orbit)).forward v.val :=
  predicate_fiber_equality_value (fun v C => Quotient.mk partition.val v = C) _ _

theorem strong_set_actual_orbit_step (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool)
    (orbit : StrongSetBlockOrbit partition) (k : Fin (StrongSetBlockCyclePeriod vertices partition orbit))
    (atom : StrongSetCycleFiber vertices partition loops ⟨orbit, k⟩) :
    strongSetTransportAtom (strongSetOrbitPhysicalStep vertices partition orbit k) atom =
      strongSetCycleStep vertices partition loops ⟨orbit, k⟩ atom := by
  let step := equivariantPartitionFiberStep partition
    ((strongSetBlockCycleLabels vertices partition).forward ⟨orbit, k⟩)
  let equality := (finite_orbit_coordinates_vertex_commutes (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition) ⟨orbit, k⟩).symm
  exact (strong_set_transport_comp step (fiberEqualityLabels (PartitionBlock partition.val) equality) atom).symm.trans
    (strong_set_transport_fiber_equality (PartitionBlock partition.val) equality (strongSetTransportAtom step atom))

theorem strong_set_orbit_chart_next (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) (k : Fin (StrongSetBlockCyclePeriod vertices partition orbit))
    (beforeLast : k.val + 1 < StrongSetBlockCyclePeriod vertices partition orbit) :
    (strongSetOrbitChart vertices partition orbit k).trans (strongSetOrbitPhysicalStep vertices partition orbit k) =
      strongSetOrbitChart vertices partition orbit
        ((cyclicPermutation (StrongSetBlockCyclePeriod vertices partition orbit)
          (finite_orbit_period_positive (quotientListing vertices partition.val)
            (equivariantPartitionBlockPermutation partition) orbit)).forward k) := by
  apply label_iso_ext
  intro v
  apply Subtype.ext
  rw [LabelIso.trans, strong_set_orbit_step_value, strong_set_orbit_chart_value, strong_set_orbit_chart_value,
    cyclic_permutation_value, Nat.mod_eq_of_lt beforeLast, label_power_succ_apply]

theorem strong_set_orbit_chart_wrap (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : StrongSetBlockOrbit partition) (k : Fin (StrongSetBlockCyclePeriod vertices partition orbit))
    (last : k.val + 1 = StrongSetBlockCyclePeriod vertices partition orbit) :
    (strongSetOrbitChart vertices partition orbit k).trans (strongSetOrbitPhysicalStep vertices partition orbit k) =
      (strongSetOrbitReturn vertices partition orbit).trans
        (strongSetOrbitChart vertices partition orbit
          ((cyclicPermutation (StrongSetBlockCyclePeriod vertices partition orbit)
            (finite_orbit_period_positive (quotientListing vertices partition.val)
              (equivariantPartitionBlockPermutation partition) orbit)).forward k)) := by
  apply label_iso_ext
  intro v
  apply Subtype.ext
  rw [LabelIso.trans, LabelIso.trans, strong_set_orbit_step_value, strong_set_orbit_chart_value,
    strong_set_orbit_chart_value, strong_set_orbit_return_value, cyclic_permutation_value, last,
    Nat.mod_self, label_power_zero_apply, ← label_power_succ_apply, last]

end ReducibleFlow.Formal

