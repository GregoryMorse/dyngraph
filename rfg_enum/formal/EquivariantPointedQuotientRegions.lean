module
public import PointedComplementQuotientRegions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def pointedComplementLocalHeaderGraph {h : V} (partition : PointedPartition V h) :
    PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition) :=
  (emptyAcyclicHeaderGraph (regionAssemblyHeaderOwner partition), fun _ _ => False)

theorem equivariant_pointed_complement_region_family_preserved {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h)
    (regions : EquivariantPointedPartitionRegions permutation fixed partition)
    (block : Quotient (pointedComplementSetoid partition.val)) :
    equivariantPartitionRegionStep (subtypeListing vertices (fun v => v ≠ h))
      (equivariantPointedComplementPartition permutation fixed partition) block
      (pointedComplementRegionFamily vertices partition.val regions.val block) =
      pointedComplementRegionFamily vertices partition.val regions.val
        ((equivariantPartitionBlockPermutation (equivariantPointedComplementPartition permutation fixed partition)).forward block) := by
  let core := sourcePoolAssemblyRelation partition.val regions.val (pointedComplementLocalHeaderGraph partition.val)
  have invariant : PermutationInvariant permutation core :=
    source_pool_assembly_invariant_of_components vertices partition.val permutation fixed partition.property
      regions.val (pointedComplementLocalHeaderGraph partition.val) regions.property
      ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  let complement := equivariantPointedComplementPartition permutation fixed partition
  let step := equivariantPartitionFiberStep complement block
  have backwardCommutes := conjugate_backward_commutes (pointedPartitionQuotientHeaderLabels partition.val)
    (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
    (equivariantPartitionBlockPermutation complement)
    (equivariant_pointed_quotient_header_commutes permutation fixed partition) block
  apply pointed_region_ext
  · apply Subtype.ext
    apply Subtype.ext
    exact (congrArg Subtype.val backwardCommutes).symm
  · funext first second
    apply propext
    change (pointedComplementRegionFamily vertices partition.val regions.val block).snd.val
      (step.backward first) (step.backward second) ↔
        (pointedComplementRegionFamily vertices partition.val regions.val
          ((equivariantPartitionBlockPermutation complement).forward block)).snd.val first second
    have preserved := invariant (step.backward first).val.val (step.backward second).val.val
    change core (permutation.backward first.val.val) (permutation.backward second.val.val) ↔
      core (permutation.forward (permutation.backward first.val.val))
        (permutation.forward (permutation.backward second.val.val)) at preserved
    rw [permutation.right_inverse, permutation.right_inverse] at preserved
    exact (pointed_complement_region_edge_iff vertices partition.val regions.val
      (pointedComplementLocalHeaderGraph partition.val) block (step.backward first) (step.backward second)).trans
      (preserved.trans (pointed_complement_region_edge_iff vertices partition.val regions.val
        (pointedComplementLocalHeaderGraph partition.val)
        ((equivariantPartitionBlockPermutation complement).forward block) first second).symm)

noncomputable def equivariantPointedComplementRegions {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h)
    (regions : EquivariantPointedPartitionRegions permutation fixed partition) :
    EquivariantPartitionRegionFamily (subtypeListing vertices (fun v => v ≠ h))
      (equivariantPointedComplementPartition permutation fixed partition) :=
  ⟨pointedComplementRegionFamily vertices partition.val regions.val,
    equivariant_pointed_complement_region_family_preserved vertices permutation fixed partition regions⟩

end ReducibleFlow.Formal

