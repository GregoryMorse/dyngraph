module
public import CycleLengthFiberSelection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def numericCycleAnchorVertex (profile : NumericCycleProfile) (anchor : NumericCycleProfileIndex profile) :
    NumericCycleProfileVertex profile :=
  cyclicAtlasOrigin (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile) anchor

def numericAnchoredCycleSelection (profile : NumericCycleProfile) (anchor : NumericCycleProfileIndex profile)
    (selected : UnrootedAnchorBlock (NumericCycleProfileIndex profile) anchor) :
    AnchoredInvariantSelection (numericCycleProfilePermutation profile) (numericCycleAnchorVertex profile anchor) :=
  (cycleAtlasAnchoredSelectionLabels (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
    (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile)
    (numericCycleAnchorVertex profile anchor)).backward selected

theorem numeric_anchored_cycle_index_inventory (profile : NumericCycleProfile) (anchor : NumericCycleProfileIndex profile)
    (vector : NumericCycleSelectionVector (numericAnchorIndexRemainder profile anchor))
    (selected : UnrootedAnchorBlock (NumericCycleProfileIndex profile) anchor)
    (same : AnchoredCycleHistogram (numericCycleProfileIndexListing profile) anchor (fun index => index.fst) selected =
      (numericAnchorHistogramVectorLabels profile anchor).forward vector) :
    CycleIndexLengthInventory (subtypeListing (numericCycleProfileIndexListing profile) selected.val)
      (fun index => numericCycleProfileIndexLength profile index.val) =
        (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector).multiplicity := by
  funext target
  change CycleIndexLengthInventory (subtypeListing (numericCycleProfileIndexListing profile) selected.val)
      (fun index => numericCycleProfileIndexLength profile index.val) target =
    numericCycleSelectionMultiplicity profile
        (numericCycleAnchorSelection profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor)) target +
      numericCycleSelectionMultiplicity (numericAnchorIndexRemainder profile anchor) vector target
  rw [congrFun (numeric_cycle_anchor_selection_inventory profile anchor.fst.val
    (numeric_anchor_index_cycle_present profile anchor)) target,
    cycle_length_inventory_anchored_selection_split]
  apply congrArg (singletonOrbitInventory anchor.fst.val target + ·)
  by_cases within : target ≤ profile.bound
  · let length : Fin (profile.bound + 1) := ⟨target, Nat.lt_succ_of_le within⟩
    have counted := cycle_length_inventory_selected_fin_tag
      (remainingCycleListing (numericCycleProfileIndexListing profile) anchor) (profile.bound + 1)
      (fun index => index.val.fst) (rootAnchorRestriction selected) length
    have observed := congrArg (fun counts => (counts length).val) same
    change (fiberSelectionVector (remainingCycleListing (numericCycleProfileIndexListing profile) anchor)
      (fun index => index.val.fst) (rootAnchorRestriction selected) length).val = (vector length).val at observed
    exact counted.trans (observed.trans
      (numeric_cycle_selection_multiplicity_at (numericAnchorIndexRemainder profile anchor) vector length).symm)
  · have above : profile.bound + 1 ≤ target := by omega
    have absent := cycle_length_inventory_fin_tag_outside
      (subtypeListing (remainingCycleListing (numericCycleProfileIndexListing profile) anchor) (rootAnchorRestriction selected))
      (profile.bound + 1) (fun index => index.val.val.fst) target above
    exact absent.trans (numeric_cycle_selection_multiplicity_outside
      (numericAnchorIndexRemainder profile anchor) vector target (by
        change profile.bound < target
        omega)).symm

theorem numeric_anchored_selected_permutation_inventory (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile)
    (vector : NumericCycleSelectionVector (numericAnchorIndexRemainder profile anchor))
    (selected : UnrootedAnchorBlock (NumericCycleProfileIndex profile) anchor)
    (same : AnchoredCycleHistogram (numericCycleProfileIndexListing profile) anchor (fun index => index.fst) selected =
      (numericAnchorHistogramVectorLabels profile anchor).forward vector) :
    PermutationOrbitInventory
      (subtypeListing (numericCycleProfileVertexListing profile) (numericAnchoredCycleSelection profile anchor selected).val.val)
      (invariantSubsetPermutation (numericCycleProfilePermutation profile) (numericAnchoredCycleSelection profile anchor selected).val) =
        (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector).multiplicity := by
  let selection := (numericAnchoredCycleSelection profile anchor selected).val
  have model := permutation_orbit_inventory_atlas
    (subtypeListing (numericCycleProfileVertexListing profile) selection.val)
    (selectedCycleListing (numericCycleProfileIndexListing profile) (numericCycleProfilePermutation profile)
      (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) selection)
    (invariantSubsetPermutation (numericCycleProfilePermutation profile) selection)
    (fun index => numericCycleProfileIndexLength profile index.val)
    (fun index => numeric_cycle_profile_index_positive profile index.val)
    (selectedCycleAtlas (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
      (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) selection)
  apply model.trans
  exact numeric_anchored_cycle_index_inventory profile anchor vector selected same

theorem numeric_anchored_remainder_permutation_inventory (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile)
    (vector : NumericCycleSelectionVector (numericAnchorIndexRemainder profile anchor))
    (selected : UnrootedAnchorBlock (NumericCycleProfileIndex profile) anchor)
    (same : AnchoredCycleHistogram (numericCycleProfileIndexListing profile) anchor (fun index => index.fst) selected =
      (numericAnchorHistogramVectorLabels profile anchor).forward vector) :
    PermutationOrbitInventory
      (subtypeListing (numericCycleProfileVertexListing profile)
        (fun vertex => ¬ (numericAnchoredCycleSelection profile anchor selected).val.val vertex))
      (invariantSubsetPermutation (numericCycleProfilePermutation profile)
        (complementInvariantPredicate (numericCycleProfilePermutation profile) (numericAnchoredCycleSelection profile anchor selected).val)) =
        (numericAnchoredRemainderProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector).multiplicity := by
  funext length
  have split := invariant_selection_cycle_inventory_split (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) (numericAnchoredCycleSelection profile anchor selected).val length
  rw [numeric_cycle_profile_permutation_inventory,
    numeric_anchored_selected_permutation_inventory profile anchor vector selected same] at split
  have arithmetic := numeric_anchored_profiles_inventory_split profile anchor.fst.val
    (numeric_anchor_index_cycle_present profile anchor) vector length
  change PermutationOrbitInventory _ _ length = _
  omega

theorem numeric_anchored_inventory_coefficient_model (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile)
    (vector : NumericCycleSelectionVector (numericAnchorIndexRemainder profile anchor))
    (selected : UnrootedAnchorBlock (NumericCycleProfileIndex profile) anchor)
    (same : AnchoredCycleHistogram (numericCycleProfileIndexListing profile) anchor (fun index => index.fst) selected =
      (numericAnchorHistogramVectorLabels profile anchor).forward vector) (inventory : Nat → Nat) :
    anchorInventoryCoefficient (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
      (numericCycleAnchorVertex profile anchor) (numericAnchoredCycleSelection profile anchor selected) inventory =
        anchorContentCell numericFixedHeaderTable numericEquivariantBlockTable
          (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
          (numericAnchoredRemainderProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector) inventory :=
  anchor_inventory_coefficient_numeric_cell (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
    (numericCycleAnchorVertex profile anchor) (numericAnchoredCycleSelection profile anchor selected)
    (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
    (numericAnchoredRemainderProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
    (numeric_anchored_selected_permutation_inventory profile anchor vector selected same)
    (numeric_anchored_remainder_permutation_inventory profile anchor vector selected same) inventory

end ReducibleFlow.Formal

