module
public import StandaloneUnlabeledCfgContent

@[expose] public section

/-! The actual last-cycle source anchor, Counter Vp, anchored gamma and
both effective smaller requests. The source Vdiv filter is retained. -/
namespace ReducibleFlow.Formal

def standaloneUnlabeledLastAnchor (profile : NumericCycleProfile)
    (nonempty : unrestrictedCycleProfileWord profile ≠ []) : NumericCycleProfileIndex profile := by
  let length := (unrestrictedCycleProfileWord profile).getLast nonempty
  have occupied : 0 < profile.multiplicity length := by
    rw [← unrestricted_profile_word_multiplicity]
    exact List.count_pos_iff.mpr (List.getLast_mem nonempty)
  have bound : length ≤ profile.bound := by
    by_cases within : length ≤ profile.bound
    · exact within
    · have none := profile.outside length (by omega)
      omega
  exact ⟨⟨length, Nat.lt_succ_of_le bound⟩, ⟨0, occupied⟩⟩

theorem standalone_unlabeled_last_anchor_literal (profile : NumericCycleProfile)
    (nonempty : unrestrictedCycleProfileWord profile ≠ []) :
    (standaloneUnlabeledLastAnchor profile nonempty).fst.val =
      (unrestrictedCycleProfileWord profile).getLast nonempty := rfl

theorem standalone_unlabeled_anchor_remainder_word (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) :
    standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile) [anchor.fst.val] =
      unrestrictedCycleProfileWord (numericAnchorIndexRemainder profile anchor) := by
  have same : (standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile) [anchor.fst.val]).Perm
      (unrestrictedCycleProfileWord (numericAnchorIndexRemainder profile anchor)) := by
    apply List.perm_iff_count.mpr
    intro target
    rw [standalone_unlabeled_ms_sub_count, unrestricted_profile_word_multiplicity,
      unrestricted_profile_word_multiplicity]
    change profile.multiplicity target - [anchor.fst.val].count target =
      (numericCycleAnchorRemainder profile anchor.fst.val
        (numeric_anchor_index_cycle_present profile anchor)).multiplicity target
    rw [congrFun (numeric_cycle_anchor_remainder_inventory profile anchor.fst.val
      (numeric_anchor_index_cycle_present profile anchor)) target]
    by_cases equal : anchor.fst.val = target
    · rw [equal]; simp [removeOrbitInventory]
    · simp [removeOrbitInventory, equal]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
    (sorted_mass_list_ordered _) (ggf_profile_word_ordered _) same

theorem standalone_unlabeled_anchor_cycle_word (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) :
    unrestrictedCycleProfileWord (numericCycleSelectedProfile profile
      (numericCycleAnchorSelection profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor))) =
      [anchor.fst.val] := by
  have same : (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile
      (numericCycleAnchorSelection profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor)))).Perm
      [anchor.fst.val] := by
    apply List.perm_iff_count.mpr
    intro target
    rw [unrestricted_profile_word_multiplicity]
    change numericCycleSelectionMultiplicity profile
      (numericCycleAnchorSelection profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor)) target = _
    rw [congrFun (numeric_cycle_anchor_selection_inventory profile anchor.fst.val
      (numeric_anchor_index_cycle_present profile anchor)) target]
    by_cases equal : anchor.fst.val = target <;> simp [singletonOrbitInventory, equal]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
    (ggf_profile_word_ordered _) (by simp) same

theorem standalone_unlabeled_anchored_selected_word (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile)
    (selected : NumericCycleSelectionVector (numericAnchorIndexRemainder profile anchor)) :
    sortedMassList (anchor.fst.val :: standaloneUnlabeledVectorWord (numericAnchorIndexRemainder profile anchor) selected) =
      unrestrictedCycleProfileWord (numericAnchoredSelectedProfile profile anchor.fst.val
        (numeric_anchor_index_cycle_present profile anchor) selected) := by
  have merged := ggf_source_sorted_profile_column
    (numericCycleSelectedProfile profile (numericCycleAnchorSelection profile anchor.fst.val
      (numeric_anchor_index_cycle_present profile anchor)))
    (numericCycleSelectedProfile (numericAnchorIndexRemainder profile anchor) selected)
  rw [standalone_unlabeled_anchor_cycle_word, List.singleton_append] at merged
  exact merged

def standaloneUnlabeledDivisibleWord (period : Nat) (word : List Nat) : List Nat :=
  word.filter (fun length => decide (length % period = 0))

theorem standalone_unlabeled_divisible_source_selection (period : Nat) (word selected : List Nat)
    (member : selected ∈ standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord period word)) :
    ∀ length, length ∈ selected → period ∣ length := by
  obtain ⟨counts, same⟩ := (standalone_unlabeled_ms_subs_support _ selected).mp member
  subst selected
  intro length present
  have original := standalone_unlabeled_ms_selected_support _ counts length present
  exact Nat.dvd_iff_mod_eq_zero.mpr (decide_eq_true_iff.mp (List.mem_filter.mp original).2)

theorem standalone_unlabeled_quotient_word_permutation (period : Nat) (first second : List Nat)
    (same : first.Perm second) :
    standaloneUnlabeledQuotientWord period first = standaloneUnlabeledQuotientWord period second :=
  sorted_mass_permutation_equal (same.map (fun length => length / period))

theorem standalone_unlabeled_anchored_gamma_native (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile)
    (selected : NumericCycleSelectionVector (numericAnchorIndexRemainder profile anchor))
    (periodIndex : Nat)
    (divisible : NumericCycleProfileDivisible
      (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) selected)
      (periodIndex + 1)) :
    standaloneUnlabeledGamma (periodIndex + 1) anchor.fst.val
      (standaloneUnlabeledVectorWord (numericAnchorIndexRemainder profile anchor) selected) =
      unrestrictedCycleProfileWord (numericCycleProfileQuotient
        (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) selected)
        (periodIndex + 1) (Nat.zero_lt_succ periodIndex)) := by
  have raw := (sorted_mass_list_permutation
    (anchor.fst.val :: standaloneUnlabeledVectorWord (numericAnchorIndexRemainder profile anchor) selected)).symm
  rw [standalone_unlabeled_anchored_selected_word] at raw
  rw [standalone_unlabeled_gamma_literal, standalone_unlabeled_quotient_word_permutation _ _ _ raw]
  exact standalone_unlabeled_quotient_word_native _ _ (Nat.zero_lt_succ periodIndex) divisible

theorem standalone_unlabeled_B_remaining_request_decreases (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile)
    (selected : NumericCycleSelectionVector (numericAnchorIndexRemainder profile anchor)) :
    (standaloneUnlabeledMsSub
      (standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile) [anchor.fst.val])
      (standaloneUnlabeledVectorWord (numericAnchorIndexRemainder profile anchor) selected)).sum <
      numericCycleProfileWeight profile := by
  rw [standalone_unlabeled_anchor_remainder_word, standalone_unlabeled_vector_word_remainder,
    unrestricted_profile_word_weight]
  exact numeric_anchored_remainder_weight_lt profile anchor.fst.val
    (numeric_anchor_index_cycle_present profile anchor) selected

theorem standalone_unlabeled_B_header_request_decreases (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile)
    (selected : NumericCycleSelectionVector (numericAnchorIndexRemainder profile anchor))
    (periodIndex : Nat)
    (divisible : NumericCycleProfileDivisible
      (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) selected)
      (periodIndex + 1))
    (occupied : 0 <
      (standaloneUnlabeledGamma (periodIndex + 1) anchor.fst.val
        (standaloneUnlabeledVectorWord (numericAnchorIndexRemainder profile anchor) selected)).count 1) :
    (standaloneUnlabeledMsSub
      (standaloneUnlabeledGamma (periodIndex + 1) anchor.fst.val
        (standaloneUnlabeledVectorWord (numericAnchorIndexRemainder profile anchor) selected)) [1]).sum <
      numericCycleProfileWeight profile := by
  rw [standalone_unlabeled_anchored_gamma_native profile anchor selected periodIndex divisible,
    standalone_unlabeled_remove_unit_native_word, unrestricted_profile_word_weight]
  have present : 0 < (numericAnchoredSelectedProfile profile anchor.fst.val
      (numeric_anchor_index_cycle_present profile anchor) selected).multiplicity (periodIndex + 1) := by
    rw [standalone_unlabeled_anchored_gamma_native profile anchor selected periodIndex divisible,
      unrestricted_profile_word_multiplicity] at occupied
    simpa only [numericCycleProfileQuotient, Nat.mul_one] using occupied
  exact Nat.lt_of_lt_of_le (numeric_single_orbit_call_decreases _ periodIndex divisible present)
    (numeric_anchored_selected_weight_le profile anchor.fst.val
      (numeric_anchor_index_cycle_present profile anchor) selected)

theorem standalone_unlabeled_actual_B_selected_positive (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) (period : Nat)
    (word : List Nat)
    (member : word ∈ standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord period
      (unrestrictedCycleProfileWord (numericAnchorIndexRemainder profile anchor)))) :
    ∀ length, length ∈ anchor.fst.val :: word → 0 < length := by
  intro length present
  rcases List.mem_cons.mp present with equal | included
  · subst length
    exact numeric_cycle_profile_index_positive profile anchor
  · obtain ⟨counts, same⟩ := (standalone_unlabeled_ms_subs_support _ word).mp member
    have original := standalone_unlabeled_ms_selected_support _ counts length (same ▸ included)
    exact unrestricted_profile_word_positive _ length (List.mem_filter.mp original).1

theorem standalone_unlabeled_word_profile_divisible (word : List Nat)
    (positive : ∀ length, length ∈ word → 0 < length) (period : Nat)
    (divides : ∀ length, length ∈ word → period ∣ length) :
    NumericCycleProfileDivisible (standaloneUnlabeledWordProfile word positive) period := by
  intro length occupied
  exact divides length.val (List.count_pos_iff.mp occupied)

theorem standalone_unlabeled_actual_B_gamma_positive (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) (periodIndex : Nat) (word : List Nat)
    (dividesAnchor : periodIndex + 1 ∣ anchor.fst.val)
    (member : word ∈ standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord (periodIndex + 1)
      (unrestrictedCycleProfileWord (numericAnchorIndexRemainder profile anchor)))) :
    ∀ length, length ∈ standaloneUnlabeledGamma (periodIndex + 1) anchor.fst.val word → 0 < length := by
  intro length present
  have raw := (sorted_mass_list_permutation _).mem_iff.mp present
  rcases List.mem_cons.mp raw with equal | included
  · have anchorPositive := numeric_cycle_profile_index_positive profile anchor
    have quotientPositive := Nat.div_pos (Nat.le_of_dvd anchorPositive dividesAnchor)
      (Nat.zero_lt_succ periodIndex)
    exact equal ▸ quotientPositive
  · obtain ⟨original, originalMember, same⟩ := List.mem_map.mp included
    have originalPositive := standalone_unlabeled_actual_B_selected_positive profile anchor
      (periodIndex + 1) word member original (List.mem_cons_of_mem anchor.fst.val originalMember)
    have divides := standalone_unlabeled_divisible_source_selection _ _ word member original originalMember
    exact same ▸ Nat.div_pos (Nat.le_of_dvd originalPositive divides) (Nat.zero_lt_succ periodIndex)

/-- Instantiation at EVERY actual source Vdiv/U branch. Divisibility and
positivity are derived from its filter/subset and physical anchor, and
the content value uses the already proved genuine native W evaluator. -/
theorem standalone_unlabeled_actual_B_gamma_content (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) (periodIndex : Nat) (word : List Nat)
    (dividesAnchor : periodIndex + 1 ∣ anchor.fst.val)
    (member : word ∈ standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord (periodIndex + 1)
      (unrestrictedCycleProfileWord (numericAnchorIndexRemainder profile anchor)))) :
    standaloneUnlabeledContentNative (periodIndex + 1)
      (standaloneUnlabeledGamma (periodIndex + 1) anchor.fst.val word)
      (standalone_unlabeled_actual_B_gamma_positive profile anchor periodIndex word dividesAnchor member) =
      (singleOrbitContentCell numericFixedHeaderTable
        (standaloneUnlabeledWordProfile (anchor.fst.val :: word)
          (standalone_unlabeled_actual_B_selected_positive profile anchor (periodIndex + 1) word member))
        periodIndex : Int) := by
  let selectedProfile := standaloneUnlabeledWordProfile (anchor.fst.val :: word)
    (standalone_unlabeled_actual_B_selected_positive profile anchor (periodIndex + 1) word member)
  have divisible : NumericCycleProfileDivisible selectedProfile (periodIndex + 1) := by
    apply standalone_unlabeled_word_profile_divisible
    intro length present
    rcases List.mem_cons.mp present with equal | included
    · exact equal ▸ dividesAnchor
    · exact standalone_unlabeled_divisible_source_selection _ _ word member length included
  have permutation : (anchor.fst.val :: word).Perm (unrestrictedCycleProfileWord selectedProfile) := by
    rw [standalone_unlabeled_word_profile_sorted]
    exact (sorted_mass_list_permutation _).symm
  have same : standaloneUnlabeledGamma (periodIndex + 1) anchor.fst.val word =
      standaloneUnlabeledQuotientWord (periodIndex + 1) (unrestrictedCycleProfileWord selectedProfile) :=
    (standalone_unlabeled_gamma_literal _ _ _).trans
      (standalone_unlabeled_quotient_word_permutation _ _ _ permutation)
  let first : {word : List Nat // ∀ length, length ∈ word → 0 < length} :=
    ⟨_, standalone_unlabeled_actual_B_gamma_positive profile anchor periodIndex word dividesAnchor member⟩
  let second : {word : List Nat // ∀ length, length ∈ word → 0 < length} :=
    ⟨_, standalone_unlabeled_quotient_content_positive_word selectedProfile periodIndex divisible⟩
  have equal : first = second := Subtype.ext same
  have moved := congrArg
    (fun gamma : {word : List Nat // ∀ length, length ∈ word → 0 < length} =>
      standaloneUnlabeledContentNative (periodIndex + 1) gamma.val gamma.property) equal
  exact moved.trans (standalone_unlabeled_quotient_content_native selectedProfile periodIndex divisible _)

end ReducibleFlow.Formal

