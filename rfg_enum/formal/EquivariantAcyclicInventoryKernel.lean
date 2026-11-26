module
public import EquivariantAcyclicSplitPartitionRecurrence
public import FiniteOrbitInventoryKernel

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem equivariant_partition_block_orbit_length_bound (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition)) :
    PermutationOrbitLength (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition) orbit ≤ vertices.elements.length :=
  Nat.le_trans (finite_permutation_orbit_length_bounded (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition) orbit) (set_partition_block_listing_bound vertices partition.val)

theorem equivariant_partition_orbit_count_inventory (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    (equivariantPartitionBlockOrbitListing vertices partition).elements.length =
      NatPrefixSum (vertices.elements.length + 1) (PartitionBlockOrbitInventory vertices partition) :=
  permutation_orbit_inventory_total (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition) vertices.elements.length
    (equivariant_partition_block_orbit_length_bound vertices partition)

theorem equivariant_partition_cross_inventory_kernel (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) :
    EquivariantPartitionAllowedCrossNumber vertices permutation selected right =
      2 ^ OrbitInventoryEdgeKernel (subtypeListing vertices selected.val).elements.length
        (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length
        (PermutationOrbitInventory (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v)) right) :=
  finite_invariant_cross_edge_inventory_kernel (subtypeListing vertices selected.val)
    (quotientListing (subtypeListing vertices (fun v => ¬ selected.val v)) right.val)
    (invariantSubsetPermutation permutation selected) (equivariantPartitionBlockPermutation right)
    (subtypeListing vertices selected.val).elements.length
    (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length
    (finite_permutation_orbit_length_bounded (subtypeListing vertices selected.val)
      (invariantSubsetPermutation permutation selected))
    (equivariant_partition_block_orbit_length_bound (subtypeListing vertices (fun v => ¬ selected.val v)) right)

noncomputable def equivariantInventorySourceCoefficient (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  if addOrbitInventories leftInventory rightInventory = inventory then
    nonemptySourceSign (NatPrefixSum ((subtypeListing vertices selected.val).elements.length + 1) leftInventory) *
      (2 ^ OrbitInventoryEdgeKernel (subtypeListing vertices selected.val).elements.length
        (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length
        (PermutationOrbitInventory (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
        rightInventory : Nat)
  else 0

/-- Only the two complete inventories enter the sieve coefficient;
all remaining per-partition weights are the actual B and D fibers. -/
theorem equivariant_split_source_inventory_coefficient (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat)
    (data : EquivariantMarkedPartitionSplit permutation) :
    equivariantSplitPartitionSourceWeight vertices permutation inventory data =
    (EquivariantPartitionRegionNumber (subtypeListing vertices data.fst.val) data.snd.fst : Int) *
      ((EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd *
        EquivariantPartitionAcyclicCoreNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd : Nat) : Int) *
      equivariantInventorySourceCoefficient vertices permutation data.fst inventory
        (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd) := by
  unfold equivariantSplitPartitionSourceWeight equivariantInventorySourceCoefficient
  rw [equivariant_partition_orbit_count_inventory, equivariant_partition_cross_inventory_kernel]
  by_cases same : addOrbitInventories
      (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst)
      (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd) = inventory
  · simp only [if_pos same, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  · simp only [if_neg same, Int.mul_zero]

end ReducibleFlow.Formal

