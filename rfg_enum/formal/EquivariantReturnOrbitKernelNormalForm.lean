module
public import EquivariantPartitionSinkReturnKernel

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

noncomputable def EquivariantTagOrbitFiberSize (vertices : FiniteListing V)
    (first : LabelIso V V) (second : LabelIso W W) (tag : V → W)
    (commutes : ∀ vertex, tag (first.forward vertex) = second.forward (tag vertex))
    (head : PermutationOrbit second) : Nat :=
  (tagFiberListing (quotientListing vertices (permutationOrbitSetoid first))
    (equivariantOrbitMap first second tag commutes) head).elements.length

noncomputable def EquivariantRequiredTagOrbits (heads : FiniteListing W)
    (second : LabelIso W W) (required : InvariantPredicate second) : List (PermutationOrbit second) := by
  classical
  exact (quotientListing heads (permutationOrbitSetoid second)).elements.filter
    (fun head => decide ((invariantPredicateOrbitLabels second).forward required head))

/-- Exact power/product normal form. Only source cycles over required
target cycles lose their empty choice; all other cycles are independent. -/
theorem equivariant_cover_tag_orbit_kernel_normal_form (vertices : FiniteListing V) (heads : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W) (tag : V → W)
    (commutes : ∀ vertex, tag (first.forward vertex) = second.forward (tag vertex))
    (required : InvariantPredicate second) :
    EquivariantCoverTagOrbitKernel vertices heads first second tag commutes required =
      ((EquivariantRequiredTagOrbits heads second required).map (fun head =>
        2 ^ EquivariantTagOrbitFiberSize vertices first second tag commutes head - 1)).prod *
        2 ^ ((quotientListing vertices (permutationOrbitSetoid first)).elements.length -
          ((EquivariantRequiredTagOrbits heads second required).map
            (EquivariantTagOrbitFiberSize vertices first second tag commutes)).sum) := by
  classical
  let tails := quotientListing vertices (permutationOrbitSetoid first)
  let classes := quotientListing heads (permutationOrbitSetoid second)
  let orbitTag := equivariantOrbitMap first second tag commutes
  let needed := (invariantPredicateOrbitLabels second).forward required
  let size := fun head => (tagFiberListing tails orbitTag head).elements.length
  have productSplit := @mixed_power_product _ classes.elements needed (fun _ => Classical.propDecidable _) size
  have allSizes := tag_fiber_size_sum tails classes orbitTag
  change (classes.elements.map size).sum = tails.elements.length at allSizes
  have split := @sum_weight_filter_split _ classes.elements needed (fun _ => Classical.propDecidable _) size
  have subtract : ∀ a b total : Nat, a + b = total → b = total - a := by
    intro a b total equality
    omega
  have exponent := subtract _ _ _ (split.trans allSizes)
  rw [exponent] at productSplit
  exact productSplit

noncomputable def EquivariantPartitionSinkOrbits {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h)
    (graph : EquivariantPointedPartitionPoolGraph permutation fixed partition) :=
  EquivariantRequiredTagOrbits (partitionRootListing vertices partition.val)
    (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
    (equivariantPointedPartitionSinkPredicate permutation fixed partition graph)

noncomputable def EquivariantPartitionReturnOrbitSize {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h)
    (head : PermutationOrbit (pointedPartitionRootPermutation partition.val permutation fixed partition.property)) : Nat :=
  EquivariantTagOrbitFiberSize (subtypeListing vertices (fun v => v ≠ h))
    (fixedRootComplementPermutation permutation h fixed)
    (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
    (regionAssemblyHeaderOwner partition.val)
    (fun tail => (pointed_partition_header_owner_commutes partition.val permutation fixed partition.property tail).symm) head

theorem equivariant_partition_sink_return_count_normal_form {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h)
    (graph : EquivariantPointedPartitionPoolGraph permutation fixed partition) :
    finiteCardinality ⟨equivariantPartitionSinkReturnBitsListing vertices permutation fixed partition graph⟩ =
      ((EquivariantPartitionSinkOrbits vertices permutation fixed partition graph).map (fun head =>
        2 ^ EquivariantPartitionReturnOrbitSize vertices permutation fixed partition head - 1)).prod *
        2 ^ ((quotientListing (subtypeListing vertices (fun v => v ≠ h))
          (permutationOrbitSetoid (fixedRootComplementPermutation permutation h fixed))).elements.length -
          ((EquivariantPartitionSinkOrbits vertices permutation fixed partition graph).map
            (EquivariantPartitionReturnOrbitSize vertices permutation fixed partition)).sum) :=
  (equivariant_partition_sink_return_kernel_count vertices permutation fixed partition graph).trans
    (equivariant_cover_tag_orbit_kernel_normal_form (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition.val) (fixedRootComplementPermutation permutation h fixed)
      (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
      (regionAssemblyHeaderOwner partition.val)
      (fun tail => (pointed_partition_header_owner_commutes partition.val permutation fixed partition.property tail).symm)
      (equivariantPointedPartitionSinkPredicate permutation fixed partition graph))

end ReducibleFlow.Formal

