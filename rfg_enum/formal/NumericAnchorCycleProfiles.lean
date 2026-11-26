module
public import CycleHistogramAnchorRemoval
public import NumericSelectedCycleProfiles

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {I : Type u}

def numericCycleAnchorSelection (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length) : NumericCycleSelectionVector profile :=
  fun index => if same : length = index.val then
    ⟨1, by
      have counts := congrArg profile.multiplicity same
      rw [← counts]
      omega⟩
  else ⟨0, Nat.zero_lt_succ _⟩

theorem numeric_cycle_anchor_selection_inventory (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length) :
    numericCycleSelectionMultiplicity profile (numericCycleAnchorSelection profile length present) =
      singletonOrbitInventory length := by
  have bounded : length ≤ profile.bound := by
    by_cases fits : length ≤ profile.bound
    · exact fits
    · have absent := profile.outside length (by omega)
      omega
  funext target
  by_cases within : target ≤ profile.bound
  · let index : Fin (profile.bound + 1) := ⟨target, Nat.lt_succ_of_le within⟩
    have observed := numeric_cycle_selection_multiplicity_at profile
      (numericCycleAnchorSelection profile length present) index
    change numericCycleSelectionMultiplicity profile (numericCycleAnchorSelection profile length present) target = _
    rw [observed]
    by_cases same : length = target <;> simp [numericCycleAnchorSelection, singletonOrbitInventory, index, same]
  · have different : length ≠ target := by
      intro same
      rw [same] at bounded
      omega
    simp [numericCycleSelectionMultiplicity, within, singletonOrbitInventory, different]

def numericCycleAnchorRemainder (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length) : NumericCycleProfile :=
  numericCycleRemainderProfile profile (numericCycleAnchorSelection profile length present)

theorem numeric_cycle_anchor_remainder_inventory (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length) :
    (numericCycleAnchorRemainder profile length present).multiplicity = removeOrbitInventory profile.multiplicity length := by
  funext target
  change profile.multiplicity target -
    numericCycleSelectionMultiplicity profile (numericCycleAnchorSelection profile length present) target = _
  rw [congrFun (numeric_cycle_anchor_selection_inventory profile length present) target]
  by_cases same : length = target <;> simp [singletonOrbitInventory, removeOrbitInventory, same]

theorem numeric_cycle_anchor_remainder_weight_lt (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length) :
    numericCycleProfileWeight (numericCycleAnchorRemainder profile length present) < numericCycleProfileWeight profile := by
  have bounded : length ≤ profile.bound := by
    by_cases fits : length ≤ profile.bound
    · exact fits
    · have absent := profile.outside length (by omega)
      omega
  let index : Fin (profile.bound + 1) := ⟨length, Nat.lt_succ_of_le bounded⟩
  have selected : (numericCycleAnchorSelection profile length present index).val = 1 := by
    simp [numericCycleAnchorSelection, index]
  have occupied : 0 < (numericCycleAnchorSelection profile length present index).val := by
    rw [selected]
    exact Nat.zero_lt_succ 0
  exact numeric_remainder_profile_weight_lt profile (numericCycleAnchorSelection profile length present)
    (numeric_selected_profile_weight_positive profile (numericCycleAnchorSelection profile length present) index occupied)

theorem numeric_cycle_anchor_remaining_listing_model (cycles : FiniteListing I) (sizes : I → Nat)
    (anchor : I) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity)
    (present : 0 < profile.multiplicity (sizes anchor)) :
    CycleIndexLengthInventory (remainingCycleListing cycles anchor) (fun index => sizes index.val) =
      (numericCycleAnchorRemainder profile (sizes anchor) present).multiplicity :=
  (cycle_length_inventory_anchor_remove cycles sizes anchor).trans
    ((congrArg (fun inventory => removeOrbitInventory inventory (sizes anchor)) same).trans
      (numeric_cycle_anchor_remainder_inventory profile (sizes anchor) present).symm)

end ReducibleFlow.Formal

