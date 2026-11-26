module
public import InvariantSubsetOrbitCounting
public import EquivariantMarkedPartitionSplitting
public import EquivariantAcyclicInventoryConfigurations
public import SourcePartitionReindexing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def equivariantMarkedPartitionSourceWeight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat)
    (data : EquivariantBlockMarkedPartition permutation) : Int :=
  if PartitionBlockOrbitInventory vertices data.fst = inventory then
    (EquivariantPartitionRegionNumber vertices data.fst : Int) *
      (nonemptySourceSign (selectionSize (equivariantPartitionBlockOrbitListing vertices data.fst).elements
        ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation data.fst)).forward data.snd)) *
      (equivariantSelectedSourceFactor vertices (quotientListing vertices data.fst.val) (Quotient.mk data.fst.val)
        permutation (equivariantPartitionBlockPermutation data.fst) (fun _ => rfl) data.snd : Int))
  else 0

theorem equivariant_partition_source_sieve_marks (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    (EquivariantPartitionRegionNumber vertices partition : Int) * equivariantPartitionSourceSieveNumber vertices partition =
    ((invariantPredicateListing (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition)).elements.map (fun marked =>
      (EquivariantPartitionRegionNumber vertices partition : Int) *
        (nonemptySourceSign (selectionSize (equivariantPartitionBlockOrbitListing vertices partition).elements
          ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward marked)) *
        (equivariantSelectedSourceFactor vertices (quotientListing vertices partition.val) (Quotient.mk partition.val)
          permutation (equivariantPartitionBlockPermutation partition) (fun _ => rfl) marked : Int)))).sum := by
  let orbits := equivariantPartitionBlockOrbitListing vertices partition
  let labels := invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)
  have elements : (predicateListing orbits.elements orbits.complete).elements = predicateCandidates orbits.elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup orbits.nodup)
  have relabeled := weighted_sum_relabel_integer (predicateListing orbits.elements orbits.complete)
    (invariantPredicateListing (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition))
    labels.symm
    (fun selected => (EquivariantPartitionRegionNumber vertices partition : Int) *
      (nonemptySourceSign (selectionSize orbits.elements selected) *
        (equivariantSelectedSourceFactor vertices (quotientListing vertices partition.val) (Quotient.mk partition.val)
          permutation (equivariantPartitionBlockPermutation partition) (fun _ => rfl) (labels.backward selected) : Int)))
    (fun marked => (EquivariantPartitionRegionNumber vertices partition : Int) *
      (nonemptySourceSign (selectionSize orbits.elements (labels.forward marked)) *
        (equivariantSelectedSourceFactor vertices (quotientListing vertices partition.val) (Quotient.mk partition.val)
          permutation (equivariantPartitionBlockPermutation partition) (fun _ => rfl) marked : Int))) (by
      intro selected
      change _ = (EquivariantPartitionRegionNumber vertices partition : Int) *
        (nonemptySourceSign (selectionSize orbits.elements (labels.forward (labels.backward selected))) * _)
      rw [labels.right_inverse]
      rfl)
  rw [elements] at relabeled
  exact (sum_map_mul_left_integer (predicateCandidates orbits.elements)
    (EquivariantPartitionRegionNumber vertices partition : Int)
    (fun selected => nonemptySourceSign (selectionSize orbits.elements selected) *
      (equivariantSelectedSourceFactor vertices (quotientListing vertices partition.val) (Quotient.mk partition.val)
        permutation (equivariantPartitionBlockPermutation partition) (fun _ => rfl) (labels.backward selected) : Int))).symm.trans relabeled

/-- The source inclusion-exclusion is indexed by actual invariant block
marks, with the complete block-orbit inventory still retained. -/
theorem equivariant_acyclic_inventory_marked_partition_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat) (nonempty : Nonempty V) :
    (EquivariantAcyclicInventoryNumber vertices permutation inventory : Int) =
    ((equivariantBlockMarkedPartitionListing vertices permutation).elements.map
      (equivariantMarkedPartitionSourceWeight vertices permutation inventory)).sum := by
  have rows := weighted_sigma_sum_integer (equivariantSetPartitionListing vertices permutation)
    (fun partition => invariantPredicateListing (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition))
    (equivariantMarkedPartitionSourceWeight vertices permutation inventory)
  refine (equivariant_acyclic_inventory_source_sieve vertices permutation inventory nonempty).trans
    (rows.trans (congrArg List.sum (List.map_congr_left ?_))).symm
  intro partition _
  by_cases same : PartitionBlockOrbitInventory vertices partition = inventory
  · simp only [equivariantMarkedPartitionSourceWeight, if_pos same]
    exact (equivariant_partition_source_sieve_marks vertices partition).symm
  · simp only [equivariantMarkedPartitionSourceWeight, if_neg same]
    exact sum_map_zero_integer _

end ReducibleFlow.Formal

