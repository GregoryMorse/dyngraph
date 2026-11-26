module
public import NumericSelectedCycleProfiles

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem invariant_selection_cycle_inventory_split (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (length : Nat) :
    PermutationOrbitInventory vertices permutation length =
      PermutationOrbitInventory (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected) length +
        PermutationOrbitInventory (subtypeListing vertices (fun vertex => ¬ selected.val vertex))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) length := by
  let left := subtypeListing vertices selected.val
  let right := subtypeListing vertices (fun vertex => ¬ selected.val vertex)
  let first := invariantSubsetPermutation permutation selected
  let second := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  have transported := permutation_orbit_inventory_relabel vertices (sumListing left right)
    (predicateLabelIso selected.val) permutation (first.sum second) (invariant_subset_split_commutes permutation selected)
  exact (congrArg (fun inventory => inventory length) transported).trans
    (sum_permutation_orbit_inventory left right first second length)

theorem actual_marked_pair_numeric_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (length : Nat) :
    (actualMarkedNumericProfile vertices permutation selected).multiplicity length +
      (actualUnmarkedNumericProfile vertices permutation selected).multiplicity length =
        (actualPermutationNumericProfile vertices permutation).multiplicity length :=
  (invariant_selection_cycle_inventory_split vertices permutation selected length).symm

end ReducibleFlow.Formal

