module
public import StandaloneUnlabeledCfgDivisibleProfiles

@[expose] public section

/-! Complete actual Vdiv/U loop, preserving choice(Vp,U) and the
ORIGINAL Vp-minus-U remainder, including all excluded cycle lengths. -/
namespace ReducibleFlow.Formal

open Classical

theorem standalone_unlabeled_divisible_whole_vector_sum (profile : NumericCycleProfile)
    (period : Nat) (value : NumericCycleSelectionVector profile → Int) :
    ((numericCycleVectorArithmeticListing (standaloneUnlabeledDivisibleProfile profile period)).elements.map
      (fun selected => numericCycleSelectionBinomial profile (standaloneUnlabeledDivisibleLift profile period selected) *
        value (standaloneUnlabeledDivisibleLift profile period selected))).sum =
      ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
        if StandaloneUnlabeledDivisibleSelection profile period selected then
          numericCycleSelectionBinomial profile selected * value selected else 0)).sum := by
  classical
  let all := numericCycleVectorArithmeticListing profile
  let filtered := numericCycleVectorArithmeticListing (standaloneUnlabeledDivisibleProfile profile period)
  let retained := subtypeListing all (StandaloneUnlabeledDivisibleSelection profile period)
  let observe := fun selected : NumericCycleSelectionVector profile =>
    numericCycleSelectionBinomial profile selected * value selected
  have moved := weighted_sum_relabel_integer filtered retained
    (standaloneUnlabeledDivisibleSelectionLabels profile period)
    (fun selected => observe (standaloneUnlabeledDivisibleLift profile period selected))
    (fun selected => observe selected.val) (fun _ => rfl)
  exact moved.trans (weighted_subtype_sum_integer all
    (StandaloneUnlabeledDivisibleSelection profile period) observe)

theorem standalone_unlabeled_source_filtered_full_vector_loop (profile : NumericCycleProfile)
    (period : Nat) (value : List Nat → List Nat → Int) :
    ((standaloneUnlabeledMsSubs
      (standaloneUnlabeledDivisibleWord period (unrestrictedCycleProfileWord profile))).map (fun word =>
        (standaloneUnlabeledMsChoice (unrestrictedCycleProfileWord profile) word : Int) *
        value word (standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile) word))).sum =
      ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
        if StandaloneUnlabeledDivisibleSelection profile period selected then
          numericCycleSelectionBinomial profile selected *
            value (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))
              (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile selected)) else 0)).sum := by
  classical
  rw [standalone_unlabeled_divisible_profile_word, standalone_unlabeled_whole_numeric_selection_loop]
  have actual :
      ((numericCycleVectorArithmeticListing (standaloneUnlabeledDivisibleProfile profile period)).elements.map
        (fun selected =>
          (standaloneUnlabeledMsChoice (unrestrictedCycleProfileWord profile)
            (standaloneUnlabeledVectorWord (standaloneUnlabeledDivisibleProfile profile period) selected) : Int) *
          value (standaloneUnlabeledVectorWord (standaloneUnlabeledDivisibleProfile profile period) selected)
            (standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile)
              (standaloneUnlabeledVectorWord (standaloneUnlabeledDivisibleProfile profile period) selected)))).sum =
      ((numericCycleVectorArithmeticListing (standaloneUnlabeledDivisibleProfile profile period)).elements.map
        (fun selected =>
          numericCycleSelectionBinomial profile (standaloneUnlabeledDivisibleLift profile period selected) *
          value (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile
            (standaloneUnlabeledDivisibleLift profile period selected)))
            (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile
              (standaloneUnlabeledDivisibleLift profile period selected))))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    rw [← standalone_unlabeled_divisible_lift_selected_word,
      standalone_unlabeled_vector_word_choice, standalone_unlabeled_vector_word_remainder]
    rfl
  exact actual.trans (standalone_unlabeled_divisible_whole_vector_sum profile period
    (fun selected => value (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))
      (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile selected))))

theorem standalone_unlabeled_source_filtered_full_word_loop (profile : NumericCycleProfile)
    (period : Nat) (value : List Nat → List Nat → Int) :
    ((standaloneUnlabeledMsSubs
      (standaloneUnlabeledDivisibleWord period (unrestrictedCycleProfileWord profile))).map (fun word =>
        (standaloneUnlabeledMsChoice (unrestrictedCycleProfileWord profile) word : Int) *
        value word (standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile) word))).sum =
      ((standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)).map (fun word =>
        if ∀ length, length ∈ word → period ∣ length then
          (standaloneUnlabeledMsChoice (unrestrictedCycleProfileWord profile) word : Int) *
            value word (standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile) word) else 0)).sum := by
  classical
  rw [standalone_unlabeled_source_filtered_full_vector_loop,
    standalone_unlabeled_whole_numeric_selection_loop]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have guards : StandaloneUnlabeledDivisibleSelection profile period selected ↔
      ∀ length, length ∈ standaloneUnlabeledVectorWord profile selected → period ∣ length := by
    constructor
    · intro allowed length member
      have occupied := List.count_pos_iff.mpr member
      rw [standaloneUnlabeledVectorWord, unrestricted_profile_word_multiplicity] at occupied
      by_cases within : length ≤ profile.bound
      · let index : Fin (profile.bound + 1) := ⟨length, Nat.lt_succ_of_le within⟩
        rw [numeric_selected_profile_multiplicity_at profile selected index] at occupied
        apply Nat.dvd_iff_mod_eq_zero.mpr
        apply Classical.byContradiction
        intro excluded
        have none := allowed index excluded
        omega
      · have none := (numericCycleSelectedProfile profile selected).outside length
          (by change profile.bound < length; omega)
        omega
    · intro divides length excluded
      apply Nat.eq_zero_of_not_pos
      intro occupied
      have present : length.val ∈ standaloneUnlabeledVectorWord profile selected := by
        apply List.count_pos_iff.mp
        rw [standaloneUnlabeledVectorWord, unrestricted_profile_word_multiplicity,
          numeric_selected_profile_multiplicity_at]
        exact occupied
      exact excluded (Nat.dvd_iff_mod_eq_zero.mp (divides length.val present))
  by_cases allowed : StandaloneUnlabeledDivisibleSelection profile period selected
  · rw [ite_eq_left allowed, ite_eq_left (guards.mp allowed), standalone_unlabeled_vector_word_choice,
      standalone_unlabeled_vector_word_remainder]
    rfl
  · rw [ite_eq_right allowed, ite_eq_right (fun divides => allowed (guards.mpr divides))]

end ReducibleFlow.Formal

