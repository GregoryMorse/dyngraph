module
public import PartitionBlockOrbitInventories
public import TransitivePermutationInventories
public import SingleOrbitPartitionRegionCoordinates

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def singletonOrbitInventory (length : Nat) : Nat → Nat := fun i => if length = i then 1 else 0

def addOrbitInventories (first second : Nat → Nat) : Nat → Nat := fun i => first i + second i

def removeOrbitInventory (inventory : Nat → Nat) (length : Nat) : Nat → Nat :=
  fun i => if length = i then inventory i - 1 else inventory i

theorem singleton_orbit_inventory_add_iff (inventory remainder : Nat → Nat) (length : Nat) :
    addOrbitInventories (singletonOrbitInventory length) remainder = inventory ↔
      0 < inventory length ∧ remainder = removeOrbitInventory inventory length := by
  constructor
  · intro same
    have atLength := congrFun same length
    change (if length = length then 1 else 0) + remainder length = inventory length at atLength
    rw [if_pos rfl] at atLength
    refine ⟨by omega, ?_⟩
    funext i
    by_cases equal : length = i
    · subst i
      change remainder length = if length = length then inventory length - 1 else inventory length
      rw [if_pos rfl]
      omega
    · have atI := congrFun same i
      change (if length = i then 1 else 0) + remainder i = inventory i at atI
      change remainder i = if length = i then inventory i - 1 else inventory i
      rw [if_neg equal, Nat.zero_add] at atI
      rw [if_neg equal]
      exact atI
  · intro conditions
    rw [conditions.2]
    funext i
    by_cases equal : length = i
    · subst i
      change (if length = length then 1 else 0) +
        (if length = length then inventory length - 1 else inventory length) = inventory length
      rw [if_pos rfl, if_pos rfl]
      have positive := conditions.1
      omega
    · change (if length = i then 1 else 0) +
        (if length = i then inventory i - 1 else inventory i) = inventory i
      rw [if_neg equal, if_neg equal, Nat.zero_add]

theorem single_orbit_partition_block_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) :
    finiteCardinality ⟨quotientListing vertices partition.val⟩ = length + 1 := by
  let labels := singleOrbitBlockPositionLabels partition
  exact (cardinality_bijection ⟨quotientListing vertices partition.val⟩ ⟨finListing (length + 1)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    ((cardinality_from_listing ⟨finListing (length + 1)⟩ (finListing (length + 1))).trans (fin_listing_length _))

theorem single_orbit_partition_block_inventory (vertices : FiniteListing V)
    {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (partition : SingleOrbitPartition permutation length anchor) :
    PartitionBlockOrbitInventory vertices (singleOrbitEquivariantPartition partition) = singletonOrbitInventory (length + 1) := by
  funext i
  have counted := transitive_permutation_inventory (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation (singleOrbitEquivariantPartition partition))
    (Quotient.mk partition.val anchor) (single_orbit_partition_block_transitive partition) i
  rw [single_orbit_partition_block_count vertices partition] at counted
  exact counted

theorem exact_single_block_orbit_inventory (vertices : FiniteListing V)
    {permutation : LabelIso V V} (length : Nat) (anchor : V)
    (partition : ExactSingleBlockOrbitPartition permutation length anchor) :
    PartitionBlockOrbitInventory vertices partition.val = singletonOrbitInventory (length + 1) :=
  single_orbit_partition_block_inventory vertices
    ((exactSingleBlockOrbitLabels permutation length anchor).forward partition)

theorem joined_partition_block_inventory_function (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) :
    PartitionBlockOrbitInventory vertices (joinEquivariantPartitions permutation selected left right) =
      addOrbitInventories (PartitionBlockOrbitInventory (subtypeListing vertices selected.val) left)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v)) right) :=
  funext (joined_partition_block_orbit_inventory vertices permutation selected left right)

end ReducibleFlow.Formal

