module
public import NumericCycleInventorySplitting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def numericCycleSelectionMarks (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    InvariantPredicate (numericCycleProfilePermutation profile) :=
  (cycleAtlasInvariantSelectionLabels (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
    (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile)).backward
      (numericCycleSelectionPredicate profile selected)

abbrev NumericSelectedCycleIndex (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :=
  SelectedCycleIndex (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
    (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) (numericCycleSelectionMarks profile selected)

def numericSelectedCycleIndexLength (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    NumericSelectedCycleIndex profile selected → Nat := fun index => numericCycleProfileIndexLength profile index.val

noncomputable def numericSelectedCycleIndexListing (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    FiniteListing (NumericSelectedCycleIndex profile selected) :=
  selectedCycleListing (numericCycleProfileIndexListing profile) (numericCycleProfilePermutation profile)
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile)
    (numericCycleSelectionMarks profile selected)

def numericSelectedCycleFiberLabels (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Fin (profile.bound + 1)) :
    LabelIso (TagFiber (numericSelectedCycleIndexLength profile selected) length.val) (Fin (selected length).val) where
  forward value := ⟨value.val.val.snd.val, by
    have chosen : numericCycleSelectionPredicate profile selected value.val.val := value.val.property
    have same : value.val.val.fst = length := Fin.ext value.property
    change value.val.val.snd.val < (selected value.val.val.fst).val at chosen
    exact Nat.lt_of_lt_of_eq chosen (congrArg (fun index : Fin (profile.bound + 1) => (selected index).val) same)⟩
  backward digit := ⟨⟨⟨length, ⟨digit.val, Nat.lt_of_lt_of_le digit.isLt (numeric_cycle_selection_bound profile selected length)⟩⟩,
    digit.isLt⟩, rfl⟩
  left_inverse := by
    rintro ⟨⟨⟨actual, digit⟩, chosen⟩, same⟩
    have equal : actual = length := Fin.ext same
    subst actual
    rfl
  right_inverse _ := Fin.ext rfl

theorem numeric_selected_cycle_length_fiber (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Fin (profile.bound + 1)) :
    (tagFiberListing (numericSelectedCycleIndexListing profile selected)
      (numericSelectedCycleIndexLength profile selected) length.val).elements.length = (selected length).val := by
  let labels := numericSelectedCycleFiberLabels profile selected length
  exact (bijection_listing_length
    (tagFiberListing (numericSelectedCycleIndexListing profile selected) (numericSelectedCycleIndexLength profile selected) length.val)
    (finListing (selected length).val) labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (fin_listing_length (selected length).val)

theorem numeric_selected_cycle_index_inventory (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    CycleIndexLengthInventory (numericSelectedCycleIndexListing profile selected) (numericSelectedCycleIndexLength profile selected) =
      (numericCycleSelectedProfile profile selected).multiplicity := by
  funext length
  by_cases within : length ≤ profile.bound
  · let index : Fin (profile.bound + 1) := ⟨length, Nat.lt_succ_of_le within⟩
    exact (cycle_index_inventory_length_fiber (numericSelectedCycleIndexListing profile selected)
      (numericSelectedCycleIndexLength profile selected) length).symm.trans
        ((numeric_selected_cycle_length_fiber profile selected index).trans
          (numeric_selected_profile_multiplicity_at profile selected index).symm)
  · have above : profile.bound < length := by omega
    have noCycles : CycleIndexLengthInventory (numericSelectedCycleIndexListing profile selected)
        (numericSelectedCycleIndexLength profile selected) length = 0 := by
      unfold CycleIndexLengthInventory
      have entries := List.map_congr_left (l := (numericSelectedCycleIndexListing profile selected).elements)
        (fun index _ => show (if numericSelectedCycleIndexLength profile selected index = length then (1 : Nat) else 0) = 0 from by
          apply if_neg
          intro same
          have bounded := index.val.fst.isLt
          change index.val.fst.val = length at same
          omega)
      exact (congrArg List.sum entries).trans (sum_map_zero_weights _)
    exact noCycles.trans ((numericCycleSelectedProfile profile selected).outside length above).symm

theorem numeric_cycle_selection_marked_inventory (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    PermutationOrbitInventory
      (subtypeListing (numericCycleProfileVertexListing profile) (numericCycleSelectionMarks profile selected).val)
      (invariantSubsetPermutation (numericCycleProfilePermutation profile) (numericCycleSelectionMarks profile selected)) =
        (numericCycleSelectedProfile profile selected).multiplicity :=
  (permutation_orbit_inventory_atlas
    (subtypeListing (numericCycleProfileVertexListing profile) (numericCycleSelectionMarks profile selected).val)
    (numericSelectedCycleIndexListing profile selected)
    (invariantSubsetPermutation (numericCycleProfilePermutation profile) (numericCycleSelectionMarks profile selected))
    (numericSelectedCycleIndexLength profile selected) (fun index => numeric_cycle_profile_index_positive profile index.val)
    (selectedCycleAtlas (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
      (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) (numericCycleSelectionMarks profile selected))).trans
        (numeric_selected_cycle_index_inventory profile selected)

theorem numeric_cycle_selection_actual_marked_profile (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
      (numericCycleSelectionMarks profile selected)).multiplicity = (numericCycleSelectedProfile profile selected).multiplicity :=
  numeric_cycle_selection_marked_inventory profile selected

theorem numeric_cycle_selection_actual_unmarked_profile (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
      (numericCycleSelectionMarks profile selected)).multiplicity = (numericCycleRemainderProfile profile selected).multiplicity := by
  funext length
  have split := invariant_selection_cycle_inventory_split (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) (numericCycleSelectionMarks profile selected) length
  rw [numeric_cycle_profile_permutation_inventory, numeric_cycle_selection_marked_inventory] at split
  have arithmetic := numeric_selection_profile_multiplicity_split profile selected length
  change PermutationOrbitInventory
    (subtypeListing (numericCycleProfileVertexListing profile) (fun vertex => ¬ (numericCycleSelectionMarks profile selected).val vertex))
    (invariantSubsetPermutation (numericCycleProfilePermutation profile)
      (complementInvariantPredicate (numericCycleProfilePermutation profile) (numericCycleSelectionMarks profile selected))) length = _
  omega

end ReducibleFlow.Formal

