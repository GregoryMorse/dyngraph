module
public import StandaloneUnlabeledCfgSubsetLoops
public import NumericArithmeticVectorRecurrences
public import PythonPartitionProfiles

@[expose] public section

/-! Both full literal source-tuple/numeric multiplicity-vector inverse
maps. These are the actual subset loop interface used by the six-table
recurrences, including zero multiplicities and arbitrary profile bounds. -/
namespace ReducibleFlow.Formal

def standaloneUnlabeledSourceSelection (profile : NumericCycleProfile) (word : List Nat)
    (member : word ∈ standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) :
    NumericCycleSelectionVector profile := fun length =>
  ⟨word.count length.val, Nat.lt_succ_of_le
    (Nat.le_trans (standalone_unlabeled_ms_subs_count_bound _ word member length.val)
      (Nat.le_of_eq (unrestricted_profile_word_multiplicity profile length.val)))⟩

def standaloneUnlabeledVectorWord (profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) : List Nat :=
  unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected)

def standaloneUnlabeledVectorCarrierCounts (profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) :
    FiberSelectionVector (finListing (unrestrictedCycleProfileWord profile).length)
      (massValueTag (unrestrictedCycleProfileWord profile)) := fun c =>
  ⟨numericCycleSelectionMultiplicity profile selected c.val, Nat.lt_succ_of_le
    (Nat.le_trans (numeric_cycle_selection_multiplicity_bound profile selected c.val)
      (Nat.le_of_eq ((unrestricted_profile_word_multiplicity profile c.val).symm.trans
        (mass_value_tag_fiber_size (unrestrictedCycleProfileWord profile) c).symm)))⟩

theorem standalone_unlabeled_vector_carrier_tuple (profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) :
    histogramSelectedTuple (finListing (unrestrictedCycleProfileWord profile).length)
      (massValueClassListing (unrestrictedCycleProfileWord profile))
      (massValueTag (unrestrictedCycleProfileWord profile)) Subtype.val
      (standaloneUnlabeledVectorCarrierCounts profile selected) =
      standaloneUnlabeledVectorWord profile selected := by
  have permutation :
      (histogramSelectedTuple (finListing (unrestrictedCycleProfileWord profile).length)
        (massValueClassListing (unrestrictedCycleProfileWord profile))
        (massValueTag (unrestrictedCycleProfileWord profile)) Subtype.val
        (standaloneUnlabeledVectorCarrierCounts profile selected)).Perm
      (standaloneUnlabeledVectorWord profile selected) := by
    apply List.perm_iff_count.mpr
    intro length
    rw [standaloneUnlabeledVectorWord, unrestricted_profile_word_multiplicity]
    by_cases present : length ∈ unrestrictedCycleProfileWord profile
    · exact mass_histogram_selected_tuple_count _ _ ⟨length, present⟩
    · have absent := fun member => present (standalone_unlabeled_ms_selected_support _
        (standaloneUnlabeledVectorCarrierCounts profile selected) length member)
      rw [List.count_eq_zero_of_not_mem absent]
      have bounded := numeric_cycle_selection_multiplicity_bound profile selected length
      have none := (unrestricted_profile_word_multiplicity profile length).symm.trans
        (List.count_eq_zero_of_not_mem present)
      change 0 = numericCycleSelectionMultiplicity profile selected length
      omega
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
    (sorted_mass_list_ordered _) (ggf_profile_word_ordered _) permutation

theorem standalone_unlabeled_vector_word_source (profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) :
    standaloneUnlabeledVectorWord profile selected ∈
      standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile) :=
  (standalone_unlabeled_ms_subs_support _ _).mpr
    ⟨standaloneUnlabeledVectorCarrierCounts profile selected,
      standalone_unlabeled_vector_carrier_tuple profile selected⟩

theorem standalone_unlabeled_source_selection_inverse (profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) :
    standaloneUnlabeledSourceSelection profile (standaloneUnlabeledVectorWord profile selected)
      (standalone_unlabeled_vector_word_source profile selected) = selected := by
  funext length
  apply Fin.ext
  exact (unrestricted_profile_word_multiplicity _ length.val).trans
    (numeric_selected_profile_multiplicity_at profile selected length)

theorem standalone_unlabeled_vector_word_inverse (profile : NumericCycleProfile)
    (word : List Nat)
    (member : word ∈ standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) :
    standaloneUnlabeledVectorWord profile (standaloneUnlabeledSourceSelection profile word member) = word := by
  have permutation :
      (standaloneUnlabeledVectorWord profile (standaloneUnlabeledSourceSelection profile word member)).Perm word := by
    apply List.perm_iff_count.mpr
    intro length
    rw [standaloneUnlabeledVectorWord, unrestricted_profile_word_multiplicity]
    by_cases within : length ≤ profile.bound
    · exact numeric_selected_profile_multiplicity_at profile _ ⟨length, Nat.lt_succ_of_le within⟩
    · have beyond : profile.bound < length := by omega
      have bounded := standalone_unlabeled_ms_subs_count_bound _ word member length
      rw [unrestricted_profile_word_multiplicity, profile.outside length beyond] at bounded
      have zero := numeric_cycle_selection_multiplicity_outside profile
        (standaloneUnlabeledSourceSelection profile word member) length beyond
      change numericCycleSelectionMultiplicity profile _ length = word.count length
      omega
  obtain ⟨counts, same⟩ := (standalone_unlabeled_ms_subs_support _ word).mp member
  have ordered : word.Pairwise (· ≤ ·) := same ▸ sorted_mass_list_ordered _
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
    (ggf_profile_word_ordered _) ordered permutation

abbrev StandaloneUnlabeledSourceSubset (profile : NumericCycleProfile) :=
  {word : List Nat // word ∈ standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)}

def standaloneUnlabeledSourceSubsetLabels (profile : NumericCycleProfile) :
    LabelIso (StandaloneUnlabeledSourceSubset profile) (NumericCycleSelectionVector profile) where
  forward word := standaloneUnlabeledSourceSelection profile word.val word.property
  backward selected := ⟨standaloneUnlabeledVectorWord profile selected,
    standalone_unlabeled_vector_word_source profile selected⟩
  left_inverse word := Subtype.ext (standalone_unlabeled_vector_word_inverse profile word.val word.property)
  right_inverse := standalone_unlabeled_source_selection_inverse profile

def standaloneUnlabeledSourceSubsetListing (profile : NumericCycleProfile) :
    FiniteListing (StandaloneUnlabeledSourceSubset profile) where
  elements := (standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)).attach
  nodup := by
    apply List.Pairwise.of_map (S := fun a b => a ≠ b) Subtype.val
      (fun _ _ different same => different (congrArg Subtype.val same))
    rw [List.attach_map_subtype_val]
    exact standalone_unlabeled_ms_subs_nodup _
  complete word := List.mem_attach _ word

theorem standalone_unlabeled_whole_numeric_selection_loop (profile : NumericCycleProfile)
    (value : List Nat → Int) :
    ((standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)).map value).sum =
      ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
        value (standaloneUnlabeledVectorWord profile selected))).sum := by
  have moved := weighted_sum_relabel_integer (standaloneUnlabeledSourceSubsetListing profile)
    (numericCycleVectorArithmeticListing profile) (standaloneUnlabeledSourceSubsetLabels profile)
    (fun word => value word.val) (fun selected => value (standaloneUnlabeledVectorWord profile selected))
    (fun word => congrArg value (standalone_unlabeled_vector_word_inverse profile word.val word.property).symm)
  change (((standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)).attach).map
    (fun word => value word.val)).sum = _ at moved
  rw [List.attach_map_val] at moved
  exact moved

theorem standalone_unlabeled_vector_word_choice (profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) :
    (standaloneUnlabeledMsChoice (unrestrictedCycleProfileWord profile)
      (standaloneUnlabeledVectorWord profile selected) : Int) =
      numericCycleSelectionBinomial profile selected := by
  let keys := (finListing (profile.bound + 1)).elements.map Fin.val
  have unique : keys.Nodup := nodup_map_on (finListing _).nodup
    (fun _ _ _ _ same => Fin.ext same)
  have supported : ∀ length, length ∈ standaloneUnlabeledVectorWord profile selected → length ∈ keys := by
    intro length member
    have occupied := List.count_pos_iff.mpr member
    rw [standaloneUnlabeledVectorWord, unrestricted_profile_word_multiplicity] at occupied
    have bound : length ≤ profile.bound := by
      by_cases within : length ≤ profile.bound
      · exact within
      · have none := numeric_cycle_selection_multiplicity_outside profile selected length (by omega)
        change 0 < numericCycleSelectionMultiplicity profile selected length at occupied
        omega
    exact List.mem_map.mpr ⟨⟨length, Nat.lt_succ_of_le bound⟩, (finListing _).complete _, rfl⟩
  rw [standalone_unlabeled_ms_choice_keys _ _ keys unique supported, List.map_map]
  unfold numericCycleSelectionBinomial
  rw [product_map_nat_cast]
  apply congrArg (fun rows : List Nat => (rows.prod : Int))
  apply List.map_congr_left
  intro length _
  dsimp only [Function.comp_apply]
  rw [unrestricted_profile_word_multiplicity, standaloneUnlabeledVectorWord,
    unrestricted_profile_word_multiplicity, numeric_selected_profile_multiplicity_at]

theorem standalone_unlabeled_vector_word_remainder (profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) :
    standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile)
      (standaloneUnlabeledVectorWord profile selected) =
      unrestrictedCycleProfileWord (numericCycleRemainderProfile profile selected) := by
  have permutation :
      (standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile)
        (standaloneUnlabeledVectorWord profile selected)).Perm
      (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile selected)) := by
    apply List.perm_iff_count.mpr
    intro length
    rw [standalone_unlabeled_ms_sub_count, unrestricted_profile_word_multiplicity,
      standaloneUnlabeledVectorWord, unrestricted_profile_word_multiplicity,
      unrestricted_profile_word_multiplicity]
    rfl
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
    (sorted_mass_list_ordered _) (ggf_profile_word_ordered _) permutation

/-- The exact source loop, including its literal selected-only product and
Counter remainder, is the entire executable arithmetic vector recurrence. -/
theorem standalone_unlabeled_whole_weighted_numeric_loop (profile : NumericCycleProfile)
    (value : List Nat → List Nat → Int) :
    ((standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)).map (fun word =>
      (standaloneUnlabeledMsChoice (unrestrictedCycleProfileWord profile) word : Int) *
      value word (standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile) word))).sum =
      ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
        numericCycleSelectionBinomial profile selected *
        value (unrestrictedCycleProfileWord (numericCycleSelectedProfile profile selected))
          (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile selected)))).sum := by
  rw [standalone_unlabeled_whole_numeric_selection_loop]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [standalone_unlabeled_vector_word_choice, standalone_unlabeled_vector_word_remainder]
  rfl

theorem standalone_unlabeled_source_pair_weight_split (profile : NumericCycleProfile)
    (word : List Nat)
    (member : word ∈ standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile)) :
    word.sum + (standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile) word).sum =
      numericCycleProfileWeight profile := by
  have inverse := standalone_unlabeled_vector_word_inverse profile word member
  rw [← inverse, standalone_unlabeled_vector_word_remainder]
  unfold standaloneUnlabeledVectorWord
  rw [unrestricted_profile_word_weight, unrestricted_profile_word_weight]
  exact numeric_selection_profile_weight_split profile _

theorem standalone_unlabeled_proper_source_weight_decreases (profile : NumericCycleProfile)
    (word : List Nat)
    (member : word ∈ standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile))
    (proper : word ≠ unrestrictedCycleProfileWord profile) : word.sum < numericCycleProfileWeight profile := by
  let selected := standaloneUnlabeledSourceSelection profile word member
  have positive : 0 < numericCycleProfileWeight (numericCycleRemainderProfile profile selected) := by
    apply Nat.pos_of_ne_zero
    intro zero
    have bounded := unrestricted_cycle_positive_size
      (unrestrictedCycleProfileWord (numericCycleRemainderProfile profile selected))
      (unrestricted_profile_word_positive _)
    rw [unrestricted_profile_word_weight, zero] at bounded
    have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bounded)
    have same : (numericCycleSelectedProfile profile selected).multiplicity = profile.multiplicity := by
      funext length
      have missing := congrArg (fun tuple => tuple.count length) empty
      rw [unrestricted_profile_word_multiplicity] at missing
      have bound := numeric_cycle_selection_multiplicity_bound profile selected length
      change profile.multiplicity length - numericCycleSelectionMultiplicity profile selected length = 0 at missing
      change numericCycleSelectionMultiplicity profile selected length = profile.multiplicity length
      omega
    apply proper
    exact (standalone_unlabeled_vector_word_inverse profile word member).symm.trans
      (ggf_profile_word_inventory_equal _ _ same)
  have smaller := numeric_selected_profile_weight_lt profile selected positive
  have inverse := congrArg List.sum (standalone_unlabeled_vector_word_inverse profile word member)
  rw [standaloneUnlabeledVectorWord, unrestricted_profile_word_weight] at inverse
  change numericCycleProfileWeight (numericCycleSelectedProfile profile selected) = word.sum at inverse
  rw [inverse] at smaller
  exact smaller

theorem standalone_unlabeled_nonempty_source_remainder_decreases (profile : NumericCycleProfile)
    (word : List Nat)
    (member : word ∈ standaloneUnlabeledMsSubs (unrestrictedCycleProfileWord profile))
    (nonempty : word ≠ []) :
    (standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile) word).sum <
      numericCycleProfileWeight profile := by
  have inverse := standalone_unlabeled_vector_word_inverse profile word member
  have positive : ∀ length, length ∈ word → 0 < length := by
    rw [← inverse]
    exact unrestricted_profile_word_positive _
  have bounded := unrestricted_cycle_positive_size word positive
  have lengthPositive : 0 < word.length := by
    cases word with
    | nil => exact False.elim (nonempty rfl)
    | cons _ _ => exact Nat.zero_lt_succ _
  have split := standalone_unlabeled_source_pair_weight_split profile word member
  omega

end ReducibleFlow.Formal

