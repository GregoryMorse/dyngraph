module
public import CycleLengthFiberSelection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

noncomputable def numericCyclePredicateVector (profile : NumericCycleProfile)
    (selected : NumericCycleProfileIndex profile → Prop) : NumericCycleSelectionVector profile :=
  (numericCycleSelectionVectorLabels profile).backward
    (fiberSelectionVector (numericCycleProfileIndexListing profile) (fun index => index.fst) selected)

def numericCyclePredicateMarks (profile : NumericCycleProfile)
    (selected : NumericCycleProfileIndex profile → Prop) : InvariantPredicate (numericCycleProfilePermutation profile) :=
  (cycleAtlasInvariantSelectionLabels (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
    (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile)).backward selected

theorem numeric_cycle_predicate_index_inventory (profile : NumericCycleProfile)
    (selected : NumericCycleProfileIndex profile → Prop) :
    CycleIndexLengthInventory (subtypeListing (numericCycleProfileIndexListing profile) selected)
      (fun index => numericCycleProfileIndexLength profile index.val) =
        (numericCycleSelectedProfile profile (numericCyclePredicateVector profile selected)).multiplicity := by
  funext target
  by_cases within : target ≤ profile.bound
  · let length : Fin (profile.bound + 1) := ⟨target, Nat.lt_succ_of_le within⟩
    have counted := cycle_length_inventory_selected_fin_tag (numericCycleProfileIndexListing profile)
      (profile.bound + 1) (fun index => index.fst) selected length
    exact counted.trans
      (numeric_selected_profile_multiplicity_at profile (numericCyclePredicateVector profile selected) length).symm
  · have above : profile.bound + 1 ≤ target := by omega
    have absent := cycle_length_inventory_fin_tag_outside (subtypeListing (numericCycleProfileIndexListing profile) selected)
      (profile.bound + 1) (fun index => index.val.fst) target above
    exact absent.trans
      ((numericCycleSelectedProfile profile (numericCyclePredicateVector profile selected)).outside target (by
        change profile.bound < target
        omega)).symm

theorem numeric_cycle_predicate_marked_inventory (profile : NumericCycleProfile)
    (selected : NumericCycleProfileIndex profile → Prop) :
    (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
      (numericCyclePredicateMarks profile selected)).multiplicity =
        (numericCycleSelectedProfile profile (numericCyclePredicateVector profile selected)).multiplicity := by
  have model := permutation_orbit_inventory_atlas
    (subtypeListing (numericCycleProfileVertexListing profile) (numericCyclePredicateMarks profile selected).val)
    (selectedCycleListing (numericCycleProfileIndexListing profile) (numericCycleProfilePermutation profile)
      (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile)
      (numericCyclePredicateMarks profile selected))
    (invariantSubsetPermutation (numericCycleProfilePermutation profile) (numericCyclePredicateMarks profile selected))
    (fun index => numericCycleProfileIndexLength profile index.val)
    (fun index => numeric_cycle_profile_index_positive profile index.val)
    (selectedCycleAtlas (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
      (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) (numericCyclePredicateMarks profile selected))
  exact model.trans (numeric_cycle_predicate_index_inventory profile selected)

theorem numeric_cycle_predicate_unmarked_inventory (profile : NumericCycleProfile)
    (selected : NumericCycleProfileIndex profile → Prop) :
    (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
      (numericCyclePredicateMarks profile selected)).multiplicity =
        (numericCycleRemainderProfile profile (numericCyclePredicateVector profile selected)).multiplicity := by
  funext length
  have split := actual_marked_pair_numeric_inventory (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) (numericCyclePredicateMarks profile selected) length
  rw [numeric_cycle_predicate_marked_inventory] at split
  change (numericCycleSelectedProfile profile (numericCyclePredicateVector profile selected)).multiplicity length +
    (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
      (numericCyclePredicateMarks profile selected)).multiplicity length =
      PermutationOrbitInventory (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) length at split
  rw [numeric_cycle_profile_permutation_inventory] at split
  have arithmetic := numeric_selection_profile_multiplicity_split profile (numericCyclePredicateVector profile selected) length
  omega

end ReducibleFlow.Formal

