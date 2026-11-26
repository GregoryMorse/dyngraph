module
public import EquivariantCoveringOrbitBits
public import EquivariantPartitionSinkCoverage

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def equivariantPartitionSinkCoverLabels {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h)
    (graph : EquivariantPointedPartitionPoolGraph permutation fixed partition) :
    LabelIso (EquivariantPartitionSinkReturnBits permutation fixed partition graph)
      (EquivariantCoverTagBits (fixedRootComplementPermutation permutation h fixed)
        (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
        (regionAssemblyHeaderOwner partition.val)
        (equivariantPointedPartitionSinkPredicate permutation fixed partition graph)) where
  forward bits := ⟨bits.val, fun c needed => by
    obtain ⟨vertex, owner, selected⟩ := bits.property c needed
    exact ⟨vertex, Subtype.ext owner, selected⟩⟩
  backward bits := ⟨bits.val, fun c needed => by
    obtain ⟨vertex, owner, selected⟩ := bits.property c needed
    exact ⟨vertex, congrArg Subtype.val owner, selected⟩⟩
  left_inverse _bits := Subtype.ext rfl
  right_inverse _bits := Subtype.ext rfl

noncomputable def EquivariantPartitionSinkReturnKernel {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h)
    (graph : EquivariantPointedPartitionPoolGraph permutation fixed partition) : Nat :=
  EquivariantCoverTagOrbitKernel (subtypeListing vertices (fun v => v ≠ h))
    (partitionRootListing vertices partition.val)
    (fixedRootComplementPermutation permutation h fixed)
    (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
    (regionAssemblyHeaderOwner partition.val)
    (fun tail => (pointed_partition_header_owner_commutes partition.val permutation fixed partition.property tail).symm)
    (equivariantPointedPartitionSinkPredicate permutation fixed partition graph)

/-- The literal invariant return-set count equals the product kernel on
the actual source/header orbit fibers. Each sink fiber is nonempty because
its own header is a legitimate source-complement vertex. -/
theorem equivariant_partition_sink_return_kernel_count {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h)
    (graph : EquivariantPointedPartitionPoolGraph permutation fixed partition) :
    finiteCardinality ⟨equivariantPartitionSinkReturnBitsListing vertices permutation fixed partition graph⟩ =
      EquivariantPartitionSinkReturnKernel vertices permutation fixed partition graph := by
  let labels := equivariantPartitionSinkCoverLabels permutation fixed partition graph
  have bridge := cardinality_bijection
    ⟨equivariantPartitionSinkReturnBitsListing vertices permutation fixed partition graph⟩
    ⟨equivariantCoverTagBitsListing (subtypeListing vertices (fun v => v ≠ h))
      (fixedRootComplementPermutation permutation h fixed)
      (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
      (regionAssemblyHeaderOwner partition.val)
      (equivariantPointedPartitionSinkPredicate permutation fixed partition graph)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact bridge.trans (equivariant_cover_tag_bits_kernel_count
    (subtypeListing vertices (fun v => v ≠ h)) (partitionRootListing vertices partition.val)
    (fixedRootComplementPermutation permutation h fixed)
    (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
    (regionAssemblyHeaderOwner partition.val)
    (fun tail => (pointed_partition_header_owner_commutes partition.val permutation fixed partition.property tail).symm)
    (equivariantPointedPartitionSinkPredicate permutation fixed partition graph)
    (fun c _ => ⟨⟨c.val, c.property.1⟩, Subtype.ext c.property.2⟩))

theorem equivariant_root_region_sink_orbit_kernel_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ =
      ((equivariantPointedPartitionListing vertices permutation h).elements.map (fun partition =>
        finiteCardinality ⟨equivariantPointedPartitionRegionsListing vertices permutation fixed partition⟩ *
          ((equivariantPointedPartitionPoolGraphListing vertices permutation fixed partition).elements.map
            (EquivariantPartitionSinkReturnKernel vertices permutation fixed partition)).sum)).sum := by
  apply (equivariant_root_region_component_factorization vertices permutation h fixed).trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  apply congrArg (fun count =>
    finiteCardinality ⟨equivariantPointedPartitionRegionsListing vertices permutation fixed partition⟩ * count)
  exact congrArg List.sum (List.map_congr_left (fun graph _ =>
    equivariant_partition_sink_return_kernel_count vertices permutation fixed partition graph))

theorem actual_fixed_header_region_sink_orbit_kernel_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    ActualFixedHeaderRegionNumber vertices permutation =
      ((equivariantPointedPartitionListing (optionListing vertices) (protectedOptionLabels permutation) none).elements.map
        (fun partition =>
          finiteCardinality ⟨equivariantPointedPartitionRegionsListing (optionListing vertices) (protectedOptionLabels permutation) rfl partition⟩ *
            ((equivariantPointedPartitionPoolGraphListing (optionListing vertices) (protectedOptionLabels permutation) rfl partition).elements.map
              (EquivariantPartitionSinkReturnKernel (optionListing vertices) (protectedOptionLabels permutation) rfl partition)).sum)).sum :=
  equivariant_root_region_sink_orbit_kernel_sum (optionListing vertices) (protectedOptionLabels permutation) none rfl

end ReducibleFlow.Formal

