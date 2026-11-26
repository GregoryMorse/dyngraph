module
public import EquivariantRestrictedCoReachSinkCounting
public import EquivariantReachedPartitionMarks

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

theorem equivariant_partition_proper_coreached_factor_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    EquivariantPartitionProperCoReachedCoreNumber pools poolPermutation vertices partition =
      ((subtypeListing (invariantPredicateListing (quotientListing vertices partition.val)
        (equivariantPartitionBlockPermutation partition))
        (fun selected => selected ≠ allInvariantPredicate (equivariantPartitionBlockPermutation partition))).elements.map
        (fun selected => equivariantSelectedCoReachSinkFactor pools vertices (quotientListing vertices partition.val)
          (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition)
          poolPermutation (fun _ => rfl) selected.val)).sum := by
  let selections := subtypeListing (invariantPredicateListing (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition))
    (fun selected => selected ≠ allInvariantPredicate (equivariantPartitionBlockPermutation partition))
  have counted := cardinality_sigma selections
    (fun selected => ⟨equivariantExactCoReachSinkPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation selected.val⟩)
    ⟨equivariantPartitionProperCoReachedGraphListing pools poolPermutation vertices partition⟩
  refine counted.trans (congrArg List.sum (List.map_congr_left ?_))
  intro selected _
  exact equivariant_selected_coreach_sink_factor_count pools vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation (fun _ => rfl) selected.val

noncomputable def equivariantMarkedPartitionCoReachedWeight (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) (data : EquivariantBlockMarkedPartition permutation) : Int :=
  if PartitionBlockOrbitInventory vertices data.fst = inventory then
    if data.snd = allInvariantPredicate (equivariantPartitionBlockPermutation data.fst) then 0 else
      (EquivariantPartitionRegionNumber vertices data.fst : Int) *
        (equivariantSelectedCoReachSinkFactor pools vertices (quotientListing vertices data.fst.val)
          (Quotient.mk data.fst.val) permutation (equivariantPartitionBlockPermutation data.fst)
          poolPermutation (fun _ => rfl) data.snd : Int)
  else 0

theorem equivariant_partition_proper_coreached_integer_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    ((EquivariantPartitionRegionNumber vertices partition *
      EquivariantPartitionProperCoReachedCoreNumber pools poolPermutation vertices partition : Nat) : Int) =
    ((invariantPredicateListing (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition)).elements.map (fun marked =>
        if marked = allInvariantPredicate (equivariantPartitionBlockPermutation partition) then 0 else
          (EquivariantPartitionRegionNumber vertices partition : Int) *
            (equivariantSelectedCoReachSinkFactor pools vertices (quotientListing vertices partition.val)
              (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition)
              poolPermutation (fun _ => rfl) marked : Int))).sum := by
  let marks := invariantPredicateListing (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
  let weight := fun marked : InvariantPredicate (equivariantPartitionBlockPermutation partition) =>
    (equivariantSelectedCoReachSinkFactor pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition)
      poolPermutation (fun _ => rfl) marked : Int)
  have count := congrArg (fun number : Nat => (number : Int))
    (equivariant_partition_proper_coreached_factor_sum pools poolPermutation vertices partition)
  have cast := nat_inventory_sum_int_cast
    (subtypeListing marks (fun marked => marked ≠ allInvariantPredicate (equivariantPartitionBlockPermutation partition))).elements
    (fun marked => equivariantSelectedCoReachSinkFactor pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation (fun _ => rfl) marked.val)
  have masked := weighted_subtype_sum_integer marks
    (fun marked => marked ≠ allInvariantPredicate (equivariantPartitionBlockPermutation partition)) weight
  have multiplied := congrArg (fun number : Int => (EquivariantPartitionRegionNumber vertices partition : Int) * number)
    (count.trans (cast.trans masked))
  rw [Int.natCast_mul]
  refine multiplied.trans ((sum_map_mul_left_integer marks.elements
    (EquivariantPartitionRegionNumber vertices partition : Int)
    (fun marked => if marked ≠ allInvariantPredicate (equivariantPartitionBlockPermutation partition)
      then weight marked else 0)).symm.trans (congrArg List.sum (List.map_congr_left ?_)))
  intro marked _
  by_cases full : marked = allInvariantPredicate (equivariantPartitionBlockPermutation partition)
  · simp only [full, ne_eq, not_true_eq_false, if_false, if_true, Int.mul_zero]
  · simp only [full, ne_eq, not_false_eq_true, if_false, if_true, weight]

theorem equivariant_proper_coreached_inventory_marked_partition_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    (EquivariantProperCoReachedInventoryNumber pools poolPermutation vertices permutation inventory : Int) =
      ((equivariantBlockMarkedPartitionListing vertices permutation).elements.map
        (equivariantMarkedPartitionCoReachedWeight pools poolPermutation vertices permutation inventory)).sum := by
  have counted := congrArg (fun number : Nat => (number : Int))
    (equivariant_proper_coreached_inventory_count_sum pools poolPermutation vertices permutation inventory)
  rw [nat_inventory_sum_int_cast] at counted
  have rows := weighted_sigma_sum_integer (equivariantSetPartitionListing vertices permutation)
    (fun partition => invariantPredicateListing (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition))
    (equivariantMarkedPartitionCoReachedWeight pools poolPermutation vertices permutation inventory)
  refine counted.trans (rows.trans (congrArg List.sum (List.map_congr_left ?_))).symm
  intro partition _
  by_cases same : PartitionBlockOrbitInventory vertices partition = inventory
  · simp only [equivariantMarkedPartitionCoReachedWeight, if_pos same]
    exact (equivariant_partition_proper_coreached_integer_sum pools poolPermutation vertices partition).symm
  · simp only [equivariantMarkedPartitionCoReachedWeight, if_neg same, Int.natCast_zero]
    exact sum_map_zero_integer _

end ReducibleFlow.Formal

