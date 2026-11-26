module
public import StrongAssignedFamilies
public import SingleOrbitPartitionRegionCoordinates

@[expose] public section

/-! Exact actual quotient-block Strong data and assignment-fiber Strong
data are bijective. No pointed/header predicate enters this interface. -/
namespace ReducibleFlow.Formal

universe u w z
variable {I : Type u} {J : Type w} {V : Type z}

theorem strong_atom_reindex_steps_commute (indices : LabelIso I J)
    (first : LabelIso I I) (second : LabelIso J J)
    (commutes : ∀ i, indices.forward (first.forward i) = second.forward (indices.forward i))
    (source : I → Type z) (destination : J → Type z)
    (sourceStep : ∀ i, LabelIso (source i) (source (first.forward i)))
    (destinationStep : ∀ j, LabelIso (destination j) (destination (second.forward j)))
    (labels : ∀ i, LabelIso (source i) (destination (indices.forward i)))
    (naturality : ∀ i, ((labels i).trans (destinationStep (indices.forward i))).trans
        (fiberEqualityLabels destination (commutes i).symm) =
      (sourceStep i).trans (labels (first.forward i)))
    (loops : Bool) (i : I) (atom : StrongSetAtom (source i) loops) :
    reindexedSectionStep indices first second commutes
      (fun j => StrongSetAtom (destination j) loops)
      (fun j => strongSetTransportAtom (destinationStep j)) i
      (strongSetTransportAtom (labels i) atom) =
    strongSetTransportAtom (labels (first.forward i)) (strongSetTransportAtom (sourceStep i) atom) := by
  change (commutes i).symm ▸
    strongSetTransportAtom (destinationStep (indices.forward i)) (strongSetTransportAtom (labels i) atom) = _
  rw [← strong_set_transport_fiber_equality destination (commutes i).symm,
    strong_set_transport_comp, strong_set_transport_comp]
  change strongSetTransportAtom
    (((labels i).trans (destinationStep (indices.forward i))).trans
      (fiberEqualityLabels destination (commutes i).symm)) atom = _
  rw [naturality, ← strong_set_transport_comp]

noncomputable def singleOrbitStrongSectionLabels {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) (loops : Bool) :
    LabelIso (StrongSetAtomSection (singleOrbitEquivariantPartition partition) loops)
      (AssignedStrongFamily (singleOrbitPartitionAssignment partition) loops) :=
  (equivariantSectionFiberLabels
    (equivariantPartitionBlockPermutation (singleOrbitEquivariantPartition partition))
    (fun C => StrongSetAtom (PartitionBlock partition.val C) loops)
    (fun C => StrongSetAtom (OrbitAssignedRegion (singleOrbitPartitionAssignment partition)
      ((singleOrbitBlockPositionLabels partition).forward C)) loops)
    (strongSetAtomStep (singleOrbitEquivariantPartition partition) loops)
    (reindexedSectionStep (singleOrbitBlockPositionLabels partition) _ _
      (single_orbit_block_positions_commute partition)
      (fun k => StrongSetAtom (OrbitAssignedRegion (singleOrbitPartitionAssignment partition) k) loops)
      (fun k => strongSetTransportAtom (orbitAssignedStep (singleOrbitPartitionAssignment partition) k)))
    (fun C => strongSetAtomTransportLabels (singleOrbitBlockFiberLabels partition C) loops)
    (strong_atom_reindex_steps_commute (singleOrbitBlockPositionLabels partition) _ _
      (single_orbit_block_positions_commute partition) (PartitionBlock partition.val)
      (OrbitAssignedRegion (singleOrbitPartitionAssignment partition))
      (equivariantPartitionFiberStep (singleOrbitEquivariantPartition partition))
      (orbitAssignedStep (singleOrbitPartitionAssignment partition))
      (singleOrbitBlockFiberLabels partition) (single_orbit_block_fiber_step_naturality partition) loops)).trans
    (equivariantSectionReindexLabels (singleOrbitBlockPositionLabels partition) _ _
      (single_orbit_block_positions_commute partition)
      (fun k => StrongSetAtom (OrbitAssignedRegion (singleOrbitPartitionAssignment partition) k) loops)
      (fun k => strongSetTransportAtom (orbitAssignedStep (singleOrbitPartitionAssignment partition) k))).symm

noncomputable def singleOrbitStrongAtomsLabels {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) (loops : Bool) :
    LabelIso (StrongSetCovariantAtoms (singleOrbitEquivariantPartition partition) loops)
      (AssignedStrongFamily (singleOrbitPartitionAssignment partition) loops) :=
  (strongSetSectionLabels (singleOrbitEquivariantPartition partition) loops).trans
    (singleOrbitStrongSectionLabels partition loops)

theorem single_orbit_strong_atoms_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) (loops : Bool) :
    finiteCardinality ⟨strongSetCovariantAtomsListing vertices loops (singleOrbitEquivariantPartition partition)⟩ =
      finiteCardinality ⟨assignedStrongFamilyListing vertices (singleOrbitPartitionAssignment partition) loops⟩ :=
  cardinality_bijection _ _ (singleOrbitStrongAtomsLabels partition loops).forward
    (singleOrbitStrongAtomsLabels partition loops).backward (singleOrbitStrongAtomsLabels partition loops).left_inverse
    (singleOrbitStrongAtomsLabels partition loops).right_inverse

end ReducibleFlow.Formal

