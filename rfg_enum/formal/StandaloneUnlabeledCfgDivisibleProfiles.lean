module
public import StandaloneUnlabeledCfgAnchors

@[expose] public section

/-! Literal Vdiv filter and BOTH complete restricted/full selection maps.
Excluded lengths have zero digits; their binomial factors are exactly1.
No source selection or native multiplicity is omitted or duplicated. -/
namespace ReducibleFlow.Formal

theorem standalone_unlabeled_divisible_word_count (period : Nat) (word : List Nat) (target : Nat) :
    (standaloneUnlabeledDivisibleWord period word).count target =
      if target % period = 0 then word.count target else 0 := by
  induction word with
  | nil => simp [standaloneUnlabeledDivisibleWord]
  | cons head word ih =>
    simp only [standaloneUnlabeledDivisibleWord] at ih ⊢
    by_cases headFits : head % period = 0
    · by_cases same : head = target
      · subst head
        simp [headFits, ih]
      · by_cases targetFits : target % period = 0 <;>
          simp [headFits, same, targetFits, ih]
    · by_cases same : head = target
      · subst head
        simp [headFits, ih]
      · by_cases targetFits : target % period = 0 <;>
          simp [headFits, same, targetFits, ih]

def standaloneUnlabeledDivisibleProfile (profile : NumericCycleProfile) (period : Nat) : NumericCycleProfile where
  bound := profile.bound
  multiplicity length := if length % period = 0 then profile.multiplicity length else 0
  zero := by simp [profile.zero]
  outside length beyond := by simp [profile.outside length beyond]

theorem standalone_unlabeled_divisible_profile_bound (profile : NumericCycleProfile)
    (period length : Nat) :
    (standaloneUnlabeledDivisibleProfile profile period).multiplicity length ≤ profile.multiplicity length := by
  unfold standaloneUnlabeledDivisibleProfile
  by_cases fits : length % period = 0 <;> simp [fits]

theorem standalone_unlabeled_divisible_profile_word (profile : NumericCycleProfile) (period : Nat) :
    standaloneUnlabeledDivisibleWord period (unrestrictedCycleProfileWord profile) =
      unrestrictedCycleProfileWord (standaloneUnlabeledDivisibleProfile profile period) := by
  have same : (standaloneUnlabeledDivisibleWord period (unrestrictedCycleProfileWord profile)).Perm
      (unrestrictedCycleProfileWord (standaloneUnlabeledDivisibleProfile profile period)) := by
    apply List.perm_iff_count.mpr
    intro length
    rw [standalone_unlabeled_divisible_word_count, unrestricted_profile_word_multiplicity,
      unrestricted_profile_word_multiplicity]
    rfl
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
    (List.Pairwise.filter _ (ggf_profile_word_ordered profile)) (ggf_profile_word_ordered _) same

def standaloneUnlabeledDivisibleLift (profile : NumericCycleProfile) (period : Nat)
    (selected : NumericCycleSelectionVector (standaloneUnlabeledDivisibleProfile profile period)) :
    NumericCycleSelectionVector profile := fun length =>
  ⟨(selected length).val, Nat.lt_succ_of_le (Nat.le_trans
    (numeric_cycle_selection_bound _ selected length)
    (standalone_unlabeled_divisible_profile_bound profile period length.val))⟩

def StandaloneUnlabeledDivisibleSelection (profile : NumericCycleProfile) (period : Nat)
    (selected : NumericCycleSelectionVector profile) : Prop :=
  ∀ length, length.val % period ≠ 0 → (selected length).val = 0

theorem standalone_unlabeled_divisible_lift_allowed (profile : NumericCycleProfile) (period : Nat)
    (selected : NumericCycleSelectionVector (standaloneUnlabeledDivisibleProfile profile period)) :
    StandaloneUnlabeledDivisibleSelection profile period (standaloneUnlabeledDivisibleLift profile period selected) := by
  intro length excluded
  have bounded := numeric_cycle_selection_bound _ selected length
  simp only [standaloneUnlabeledDivisibleProfile, ite_eq_right excluded] at bounded
  exact Nat.eq_zero_of_le_zero bounded

def standaloneUnlabeledDivisibleRestrict (profile : NumericCycleProfile) (period : Nat)
    (selected : NumericCycleSelectionVector profile)
    (allowed : StandaloneUnlabeledDivisibleSelection profile period selected) :
    NumericCycleSelectionVector (standaloneUnlabeledDivisibleProfile profile period) := fun length =>
  ⟨(selected length).val, by
    by_cases fits : length.val % period = 0
    · change (selected length).val < (if length.val % period = 0 then profile.multiplicity length.val else 0) + 1
      rw [ite_eq_left fits]
      exact (selected length).isLt
    · change (selected length).val < (if length.val % period = 0 then profile.multiplicity length.val else 0) + 1
      rw [ite_eq_right fits, allowed length fits]
      exact Nat.zero_lt_succ 0⟩

theorem standalone_unlabeled_divisible_lift_restrict (profile : NumericCycleProfile) (period : Nat)
    (selected : NumericCycleSelectionVector profile)
    (allowed : StandaloneUnlabeledDivisibleSelection profile period selected) :
    standaloneUnlabeledDivisibleLift profile period
      (standaloneUnlabeledDivisibleRestrict profile period selected allowed) = selected :=
  funext (fun _ => Fin.ext rfl)

theorem standalone_unlabeled_divisible_restrict_lift (profile : NumericCycleProfile) (period : Nat)
    (selected : NumericCycleSelectionVector (standaloneUnlabeledDivisibleProfile profile period)) :
    standaloneUnlabeledDivisibleRestrict profile period
      (standaloneUnlabeledDivisibleLift profile period selected)
      (standalone_unlabeled_divisible_lift_allowed profile period selected) = selected :=
  funext (fun _ => Fin.ext rfl)

def standaloneUnlabeledDivisibleSelectionLabels (profile : NumericCycleProfile) (period : Nat) :
    LabelIso (NumericCycleSelectionVector (standaloneUnlabeledDivisibleProfile profile period))
      {selected : NumericCycleSelectionVector profile // StandaloneUnlabeledDivisibleSelection profile period selected} where
  forward selected := ⟨standaloneUnlabeledDivisibleLift profile period selected,
    standalone_unlabeled_divisible_lift_allowed profile period selected⟩
  backward selected := standaloneUnlabeledDivisibleRestrict profile period selected.val selected.property
  left_inverse := standalone_unlabeled_divisible_restrict_lift profile period
  right_inverse selected := Subtype.ext (standalone_unlabeled_divisible_lift_restrict profile period selected.val selected.property)

theorem standalone_unlabeled_divisible_lift_binomial (profile : NumericCycleProfile) (period : Nat)
    (selected : NumericCycleSelectionVector (standaloneUnlabeledDivisibleProfile profile period)) :
    numericCycleSelectionBinomial (standaloneUnlabeledDivisibleProfile profile period) selected =
      numericCycleSelectionBinomial profile (standaloneUnlabeledDivisibleLift profile period selected) := by
  unfold numericCycleSelectionBinomial
  apply congrArg List.prod
  apply List.map_congr_left
  intro length _
  by_cases fits : length.val % period = 0
  · simp only [standaloneUnlabeledDivisibleProfile, ite_eq_left fits, standaloneUnlabeledDivisibleLift]
  · have zero := standalone_unlabeled_divisible_lift_allowed profile period selected length fits
    change (Binomial (if length.val % period = 0 then profile.multiplicity length.val else 0) (selected length).val : Int) = _
    rw [ite_eq_right fits]
    change (Binomial 0 (selected length).val : Int) = (Binomial (profile.multiplicity length.val) (selected length).val : Int)
    change (selected length).val = 0 at zero
    rw [zero, binomial_zero_column, binomial_zero_column]

theorem standalone_unlabeled_divisible_lift_selected_inventory (profile : NumericCycleProfile) (period : Nat)
    (selected : NumericCycleSelectionVector (standaloneUnlabeledDivisibleProfile profile period)) :
    (numericCycleSelectedProfile profile (standaloneUnlabeledDivisibleLift profile period selected)).multiplicity =
      (numericCycleSelectedProfile (standaloneUnlabeledDivisibleProfile profile period) selected).multiplicity := by
  funext length
  by_cases within : length ≤ profile.bound
  · let index : Fin (profile.bound + 1) := ⟨length, Nat.lt_succ_of_le within⟩
    exact (numeric_selected_profile_multiplicity_at profile _ index).trans
      (numeric_selected_profile_multiplicity_at (standaloneUnlabeledDivisibleProfile profile period) selected index).symm
  · exact ((numericCycleSelectedProfile profile _).outside length (by change profile.bound < length; omega)).trans
      ((numericCycleSelectedProfile (standaloneUnlabeledDivisibleProfile profile period) selected).outside length
        (by change profile.bound < length; omega)).symm

theorem standalone_unlabeled_divisible_lift_selected_word (profile : NumericCycleProfile) (period : Nat)
    (selected : NumericCycleSelectionVector (standaloneUnlabeledDivisibleProfile profile period)) :
    standaloneUnlabeledVectorWord profile (standaloneUnlabeledDivisibleLift profile period selected) =
      standaloneUnlabeledVectorWord (standaloneUnlabeledDivisibleProfile profile period) selected :=
  ggf_profile_word_inventory_equal _ _ (standalone_unlabeled_divisible_lift_selected_inventory profile period selected)

end ReducibleFlow.Formal

