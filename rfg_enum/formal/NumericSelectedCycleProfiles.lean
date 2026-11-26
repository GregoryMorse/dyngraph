module
public import NumericCycleSelectionVectors

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u

def numericCycleSelectionMultiplicity (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Nat) : Nat :=
  if within : length ≤ profile.bound then (selected ⟨length, Nat.lt_succ_of_le within⟩).val else 0

theorem numeric_cycle_selection_multiplicity_at (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Fin (profile.bound + 1)) : numericCycleSelectionMultiplicity profile selected length.val = (selected length).val := by
  unfold numericCycleSelectionMultiplicity
  rw [dif_pos (Nat.le_of_lt_succ length.isLt)]

theorem numeric_cycle_selection_multiplicity_bound (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Nat) : numericCycleSelectionMultiplicity profile selected length ≤ profile.multiplicity length := by
  unfold numericCycleSelectionMultiplicity
  by_cases within : length ≤ profile.bound
  · rw [dif_pos within]
    exact numeric_cycle_selection_bound profile selected ⟨length, Nat.lt_succ_of_le within⟩
  · rw [dif_neg within]
    exact Nat.zero_le _

theorem numeric_cycle_selection_multiplicity_zero (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    numericCycleSelectionMultiplicity profile selected 0 = 0 := by
  have bounded := numeric_cycle_selection_multiplicity_bound profile selected 0
  rw [profile.zero] at bounded
  omega

theorem numeric_cycle_selection_multiplicity_outside (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Nat) (above : profile.bound < length) : numericCycleSelectionMultiplicity profile selected length = 0 := by
  unfold numericCycleSelectionMultiplicity
  exact dif_neg (by omega)

def numericCycleSelectedProfile (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := numericCycleSelectionMultiplicity profile selected
  zero := numeric_cycle_selection_multiplicity_zero profile selected
  outside := numeric_cycle_selection_multiplicity_outside profile selected

def numericCycleRemainderProfile (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity length := profile.multiplicity length - numericCycleSelectionMultiplicity profile selected length
  zero := by rw [profile.zero]; exact Nat.zero_sub _
  outside length above := by rw [profile.outside length above]; exact Nat.zero_sub _

theorem numeric_selected_profile_multiplicity_at (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Fin (profile.bound + 1)) :
    (numericCycleSelectedProfile profile selected).multiplicity length.val = (selected length).val :=
  numeric_cycle_selection_multiplicity_at profile selected length

theorem numeric_remainder_profile_multiplicity_at (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Fin (profile.bound + 1)) :
    (numericCycleRemainderProfile profile selected).multiplicity length.val = profile.multiplicity length.val - (selected length).val :=
  congrArg (fun count => profile.multiplicity length.val - count) (numeric_cycle_selection_multiplicity_at profile selected length)

theorem numeric_selection_profile_multiplicity_split (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Nat) : (numericCycleSelectedProfile profile selected).multiplicity length +
      (numericCycleRemainderProfile profile selected).multiplicity length = profile.multiplicity length := by
  have bounded := numeric_cycle_selection_multiplicity_bound profile selected length
  change numericCycleSelectionMultiplicity profile selected length +
    (profile.multiplicity length - numericCycleSelectionMultiplicity profile selected length) = profile.multiplicity length
  omega

theorem numeric_selection_profile_weight_split (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    numericCycleProfileWeight (numericCycleSelectedProfile profile selected) +
      numericCycleProfileWeight (numericCycleRemainderProfile profile selected) = numericCycleProfileWeight profile := by
  change ((finListing (profile.bound + 1)).elements.map (fun length =>
      length.val * (numericCycleSelectedProfile profile selected).multiplicity length.val)).sum +
    ((finListing (profile.bound + 1)).elements.map (fun length =>
      length.val * (numericCycleRemainderProfile profile selected).multiplicity length.val)).sum = _
  rw [← sum_map_add_weights]
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  rw [← Nat.mul_add, numeric_selection_profile_multiplicity_split]

theorem numeric_selected_profile_weight_le (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    numericCycleProfileWeight (numericCycleSelectedProfile profile selected) ≤ numericCycleProfileWeight profile := by
  have split := numeric_selection_profile_weight_split profile selected
  omega

theorem numeric_remainder_profile_weight_le (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    numericCycleProfileWeight (numericCycleRemainderProfile profile selected) ≤ numericCycleProfileWeight profile := by
  have split := numeric_selection_profile_weight_split profile selected
  omega

theorem numeric_remainder_profile_weight_lt (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (nonempty : 0 < numericCycleProfileWeight (numericCycleSelectedProfile profile selected)) :
    numericCycleProfileWeight (numericCycleRemainderProfile profile selected) < numericCycleProfileWeight profile := by
  have split := numeric_selection_profile_weight_split profile selected
  omega

theorem numeric_selected_profile_weight_lt (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (proper : 0 < numericCycleProfileWeight (numericCycleRemainderProfile profile selected)) :
    numericCycleProfileWeight (numericCycleSelectedProfile profile selected) < numericCycleProfileWeight profile := by
  have split := numeric_selection_profile_weight_split profile selected
  omega

theorem numeric_sum_term_le {A : Type u} (labels : List A) (weight : A → Nat) (item : A) (member : item ∈ labels) :
    weight item ≤ (labels.map weight).sum := by
  induction labels with
  | nil => cases member
  | cons first rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp member with same | remaining
    · subst first
      omega
    · have smaller := ih remaining
      omega

theorem numeric_selected_profile_weight_positive (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Fin (profile.bound + 1)) (occupied : 0 < (selected length).val) :
    0 < numericCycleProfileWeight (numericCycleSelectedProfile profile selected) := by
  have bounded := numeric_cycle_selection_bound profile selected length
  have positiveLength : 0 < length.val := by
    by_cases zero : length.val = 0
    · have noCycles := (congrArg profile.multiplicity zero).trans profile.zero
      have none : (selected length).val ≤ 0 := Nat.le_trans bounded (Nat.le_of_eq noCycles)
      omega
    · omega
  have term := numeric_sum_term_le (finListing (profile.bound + 1)).elements
    (fun index => index.val * (numericCycleSelectedProfile profile selected).multiplicity index.val) length
    ((finListing (profile.bound + 1)).complete length)
  rw [numeric_selected_profile_multiplicity_at] at term
  have product := Nat.mul_pos positiveLength occupied
  change length.val * (selected length).val ≤ numericCycleProfileWeight (numericCycleSelectedProfile profile selected) at term
  omega

end ReducibleFlow.Formal

