module
public import StandaloneUnlabeledCfgFilteredLoops
public import StandaloneLabeledCfgSparseDictionary

@[expose] public section

/-! ENTIRE literal B producer: ascending divisor loop, actual Vdiv/U
schedule, content-zero skip, every child .items including zero values,
sorted K2+(l,) and assignment get(default0)+ch*b. These are source
transition proofs; the recursive child/cache count model remains separate. -/
namespace ReducibleFlow.Formal

def standaloneUnlabeledIncrementLoop (entries table : FiniteWeightedTable (List Nat)) :
    FiniteWeightedTable (List Nat) :=
  entries.foldl (fun out entry => standaloneCfgDictionaryWrite
    (entry.fst, standaloneCfgDictionaryRead out entry.fst + entry.snd) out) table

theorem standalone_unlabeled_increment_loop_observation
    (entries table : FiniteWeightedTable (List Nat)) (observe : List Nat → Int) :
    weightedTableObservation (standaloneUnlabeledIncrementLoop entries table) observe =
      weightedTableObservation table observe + weightedTableObservation entries observe := by
  induction entries generalizing table with
  | nil => simp only [standaloneUnlabeledIncrementLoop, List.foldl_nil, weightedTableObservation,
      List.map_nil, List.sum_nil, Int.add_zero]
  | cons head tail ih =>
    change weightedTableObservation (standaloneUnlabeledIncrementLoop tail
      (standaloneCfgDictionaryWrite (head.fst, standaloneCfgDictionaryRead table head.fst + head.snd) table)) observe = _
    rw [ih, standalone_cfg_dictionary_assignment_as_increment, weighted_table_insert_observation]
    change weightedTableObservation table observe + head.snd * observe head.fst +
      weightedTableObservation tail observe = weightedTableObservation table observe +
        (head.snd * observe head.fst + weightedTableObservation tail observe)
    exact Int.add_assoc _ _ _

theorem standalone_unlabeled_increment_loop_unique (entries table : FiniteWeightedTable (List Nat))
    (unique : (table.map Prod.fst).Nodup) :
    ((standaloneUnlabeledIncrementLoop entries table).map Prod.fst).Nodup := by
  induction entries generalizing table with
  | nil => exact unique
  | cons head tail ih => exact ih _ (standalone_cfg_dictionary_write_unique _ table unique)

def standaloneUnlabeledBTerms (content : Nat → List Nat → Int)
    (blocks : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat) : FiniteWeightedTable (List Nat) :=
  if word = [] then [([], 1)] else
    let largest := word.getLast?.getD 0
    let previous := standaloneUnlabeledMsSub word [largest]
    (List.range' 1 largest).flatMap (fun period =>
      if largest % period = 0 then
        (standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord period previous)).flatMap (fun selected =>
          let gamma := standaloneUnlabeledGamma period largest selected
          let scalar := content period gamma
          if scalar = 0 then [] else
            (blocks (standaloneUnlabeledMsSub previous selected)).map (fun entry =>
              (sortedMassList (entry.fst ++ [period]),
                (standaloneUnlabeledMsChoice previous selected : Int) * scalar * entry.snd)))
      else [])

def standaloneUnlabeledBRow (content : Nat → List Nat → Int)
    (blocks : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat) : FiniteWeightedTable (List Nat) :=
  standaloneUnlabeledIncrementLoop (standaloneUnlabeledBTerms content blocks word) []

def standaloneUnlabeledBLoopObservation (content : Nat → List Nat → Int)
    (blocks : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat) (observe : List Nat → Int) : Int :=
  if word = [] then observe [] else
    let largest := word.getLast?.getD 0
    let previous := standaloneUnlabeledMsSub word [largest]
    ((List.range' 1 largest).map (fun period =>
      if largest % period = 0 then
        ((standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord period previous)).map (fun selected =>
          let gamma := standaloneUnlabeledGamma period largest selected
          let scalar := content period gamma
          if scalar = 0 then 0 else
            (standaloneUnlabeledMsChoice previous selected : Int) * scalar *
              weightedTableObservation (blocks (standaloneUnlabeledMsSub previous selected))
                (fun child => observe (sortedMassList (child ++ [period]))))).sum
      else 0)).sum

theorem standalone_unlabeled_B_terms_whole_observation (content : Nat → List Nat → Int)
    (blocks : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat) (observe : List Nat → Int) :
    weightedTableObservation (standaloneUnlabeledBTerms content blocks word) observe =
      standaloneUnlabeledBLoopObservation content blocks word observe := by
  unfold standaloneUnlabeledBTerms standaloneUnlabeledBLoopObservation
  by_cases empty : word = []
  · rw [ite_eq_left empty, ite_eq_left empty]
    simp only [weightedTableObservation, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.one_mul, Int.add_zero]
  · rw [ite_eq_right empty, ite_eq_right empty]
    unfold weightedTableObservation
    rw [flat_map_weight_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro period _
    by_cases divides : word.getLast?.getD 0 % period = 0
    · rw [ite_eq_left divides, ite_eq_left divides, flat_map_weight_sum_integer]
      apply congrArg List.sum
      apply List.map_congr_left
      intro selected _
      by_cases zero : content period (standaloneUnlabeledGamma period (word.getLast?.getD 0) selected) = 0
      · rw [ite_eq_left zero, ite_eq_left zero]; rfl
      · rw [ite_eq_right zero, ite_eq_right zero, List.map_map]
        dsimp only [Function.comp_apply]
        rw [← sum_map_mul_left_integer]
        apply congrArg List.sum
        apply List.map_congr_left
        intro entry _
        exact Int.mul_assoc _ _ _
    · rw [ite_eq_right divides, ite_eq_right divides]; rfl

theorem standalone_unlabeled_B_row_whole_observation (content : Nat → List Nat → Int)
    (blocks : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat) (observe : List Nat → Int) :
    weightedTableObservation (standaloneUnlabeledBRow content blocks word) observe =
      standaloneUnlabeledBLoopObservation content blocks word observe := by
  rw [standaloneUnlabeledBRow, standalone_unlabeled_increment_loop_observation]
  exact (Int.zero_add _).trans (standalone_unlabeled_B_terms_whole_observation content blocks word observe)

theorem standalone_unlabeled_B_row_every_key (content : Nat → List Nat → Int)
    (blocks : List Nat → FiniteWeightedTable (List Nat)) (word key : List Nat) :
    weightedTableLookup (standaloneUnlabeledBRow content blocks word) key =
      standaloneUnlabeledBLoopObservation content blocks word (fun child => if child = key then 1 else 0) :=
  standalone_unlabeled_B_row_whole_observation content blocks word _

theorem standalone_unlabeled_B_row_unique_keys (content : Nat → List Nat → Int)
    (blocks : List Nat → FiniteWeightedTable (List Nat)) (word : List Nat) :
    ((standaloneUnlabeledBRow content blocks word).map Prod.fst).Nodup :=
  standalone_unlabeled_increment_loop_unique _ [] List.nodup_nil

theorem standalone_unlabeled_B_row_actual_getter (content : Nat → List Nat → Int)
    (blocks : List Nat → FiniteWeightedTable (List Nat)) (word key : List Nat) :
    standaloneCfgDictionaryRead (standaloneUnlabeledBRow content blocks word) key =
      standaloneUnlabeledBLoopObservation content blocks word (fun child => if child = key then 1 else 0) := by
  rw [standalone_cfg_dictionary_read_whole_lookup _
    (standalone_unlabeled_B_row_unique_keys content blocks word), standalone_unlabeled_B_row_every_key]

theorem standalone_unlabeled_B_row_empty (content : Nat → List Nat → Int)
    (blocks : List Nat → FiniteWeightedTable (List Nat)) :
    standaloneUnlabeledBRow content blocks [] = [([], 1)] := by
  simp [standaloneUnlabeledBRow, standaloneUnlabeledBTerms, standaloneUnlabeledIncrementLoop,
    standaloneCfgDictionaryRead, standaloneCfgDictionaryWrite]

open Classical

/-- Full actual row observation in ORIGINAL anchored vector coordinates.
All filtered selections, original complements, phase keys and zero skips
are retained. No child table or content correctness is an assumption. -/
theorem standalone_unlabeled_B_whole_source_vector_row (content : Nat → List Nat → Int)
    (blocks : List Nat → FiniteWeightedTable (List Nat)) (profile : NumericCycleProfile)
    (nonempty : unrestrictedCycleProfileWord profile ≠ []) (observe : List Nat → Int) :
    weightedTableObservation (standaloneUnlabeledBRow content blocks (unrestrictedCycleProfileWord profile)) observe =
      let anchor := standaloneUnlabeledLastAnchor profile nonempty
      let previous := numericAnchorIndexRemainder profile anchor
      ((List.range' 1 anchor.fst.val).map (fun period =>
        if anchor.fst.val % period = 0 then
          ((numericCycleVectorArithmeticListing previous).elements.map (fun selected =>
            if StandaloneUnlabeledDivisibleSelection previous period selected then
              numericCycleSelectionBinomial previous selected *
                (let word := unrestrictedCycleProfileWord (numericCycleSelectedProfile previous selected)
                 let scalar := content period (standaloneUnlabeledGamma period anchor.fst.val word)
                 if scalar = 0 then 0 else scalar *
                   weightedTableObservation
                     (blocks (unrestrictedCycleProfileWord (numericCycleRemainderProfile previous selected)))
                     (fun child => observe (sortedMassList (child ++ [period]))))
            else 0)).sum
        else 0)).sum := by
  classical
  rw [standalone_unlabeled_B_row_whole_observation, standaloneUnlabeledBLoopObservation,
    ite_eq_right nonempty, List.getLast?_eq_some_getLast nonempty]
  let anchor := standaloneUnlabeledLastAnchor profile nonempty
  have last : (unrestrictedCycleProfileWord profile).getLast nonempty = anchor.fst.val :=
    (standalone_unlabeled_last_anchor_literal profile nonempty).symm
  change ((List.range' 1 ((unrestrictedCycleProfileWord profile).getLast nonempty)).map _).sum = _
  rw [last]
  dsimp only [Option.getD]
  rw [standalone_unlabeled_anchor_remainder_word]
  apply congrArg List.sum
  apply List.map_congr_left
  intro period _
  by_cases divides : anchor.fst.val % period = 0
  · rw [ite_eq_left divides, ite_eq_left divides]
    have normalized :
        ((standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord period
          (unrestrictedCycleProfileWord (numericAnchorIndexRemainder profile anchor)))).map (fun word =>
          if content period (standaloneUnlabeledGamma period anchor.fst.val word) = 0 then 0 else
            (standaloneUnlabeledMsChoice (unrestrictedCycleProfileWord (numericAnchorIndexRemainder profile anchor)) word : Int) *
            content period (standaloneUnlabeledGamma period anchor.fst.val word) *
            weightedTableObservation (blocks (standaloneUnlabeledMsSub
              (unrestrictedCycleProfileWord (numericAnchorIndexRemainder profile anchor)) word))
              (fun child => observe (sortedMassList (child ++ [period]))))).sum =
        ((standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord period
          (unrestrictedCycleProfileWord (numericAnchorIndexRemainder profile anchor)))).map (fun word =>
          (standaloneUnlabeledMsChoice (unrestrictedCycleProfileWord (numericAnchorIndexRemainder profile anchor)) word : Int) *
          (if content period (standaloneUnlabeledGamma period anchor.fst.val word) = 0 then 0 else
            content period (standaloneUnlabeledGamma period anchor.fst.val word) *
            weightedTableObservation (blocks (standaloneUnlabeledMsSub
              (unrestrictedCycleProfileWord (numericAnchorIndexRemainder profile anchor)) word))
              (fun child => observe (sortedMassList (child ++ [period])))))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro word _
      by_cases zero : content period (standaloneUnlabeledGamma period anchor.fst.val word) = 0
      · rw [ite_eq_left zero, ite_eq_left zero, Int.mul_zero]
      · rw [ite_eq_right zero, ite_eq_right zero, Int.mul_assoc]
    exact normalized.trans (standalone_unlabeled_source_filtered_full_vector_loop
      (numericAnchorIndexRemainder profile anchor) period (fun word remainder =>
        if content period (standaloneUnlabeledGamma period anchor.fst.val word) = 0 then 0 else
          content period (standaloneUnlabeledGamma period anchor.fst.val word) *
          weightedTableObservation (blocks remainder)
            (fun child => observe (sortedMassList (child ++ [period])))))
  · rw [ite_eq_right divides, ite_eq_right divides]

theorem standalone_unlabeled_B_removed_output_word (output : NumericCycleProfile)
    (period : Nat) (positive : 0 < period) :
    standaloneUnlabeledMsSub (unrestrictedCycleProfileWord output) [period] =
      unrestrictedCycleProfileWord (numericInventoryRemoveCycle output period positive) := by
  have same : (standaloneUnlabeledMsSub (unrestrictedCycleProfileWord output) [period]).Perm
      (unrestrictedCycleProfileWord (numericInventoryRemoveCycle output period positive)) := by
    apply List.perm_iff_count.mpr
    intro length
    rw [standalone_unlabeled_ms_sub_count, unrestricted_profile_word_multiplicity,
      unrestricted_profile_word_multiplicity]
    by_cases equal : period = length
    · subst length; simp [numericInventoryRemoveCycle, removeOrbitInventory]
    · simp [numericInventoryRemoveCycle, removeOrbitInventory, equal]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
    (sorted_mass_list_ordered _) (ggf_profile_word_ordered _) same

/-- The source column is a BLOCK-ORBIT PERIOD. Appending it matches an
output key exactly when that period is present and the child has precisely
the output-minus-one-period tuple; every output length is preserved. -/
theorem standalone_unlabeled_B_added_key_iff (output : NumericCycleProfile)
    (period : Nat) (positive : 0 < period) (child : List Nat) (ordered : child.Pairwise (· ≤ ·)) :
    sortedMassList (child ++ [period]) = unrestrictedCycleProfileWord output ↔
      0 < output.multiplicity period ∧
      child = unrestrictedCycleProfileWord (numericInventoryRemoveCycle output period positive) := by
  constructor
  · intro same
    have counts : ∀ length,
        child.count length + [period].count length = output.multiplicity length := by
      intro length
      have counted := congrArg (fun word => word.count length) same
      rw [(sorted_mass_list_permutation _).count_eq, List.count_append,
        unrestricted_profile_word_multiplicity] at counted
      exact counted
    have occupied := counts period
    simp only [List.count_cons_self, List.count_nil] at occupied
    have present : 0 < output.multiplicity period := by omega
    refine ⟨present, ?_⟩
    have permutation : child.Perm (unrestrictedCycleProfileWord (numericInventoryRemoveCycle output period positive)) := by
      apply List.perm_iff_count.mpr
      intro length
      have value := counts length
      rw [unrestricted_profile_word_multiplicity]
      change child.count length = removeOrbitInventory output.multiplicity period length
      by_cases equal : period = length
      · rw [equal] at value ⊢
        simp only [List.count_cons_self, List.count_nil] at value
        simp only [removeOrbitInventory, ite_true]
        omega
      · simp only [List.count_cons_of_ne equal, List.count_nil, Nat.add_zero] at value
        simpa only [removeOrbitInventory, ite_eq_right equal] using value
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
      ordered (ggf_profile_word_ordered _) permutation
  · rintro ⟨present, rfl⟩
    have permutation :
        ((unrestrictedCycleProfileWord (numericInventoryRemoveCycle output period positive)) ++ [period]).Perm
        (unrestrictedCycleProfileWord output) := by
      apply List.perm_iff_count.mpr
      intro length
      rw [List.count_append, unrestricted_profile_word_multiplicity, unrestricted_profile_word_multiplicity]
      change removeOrbitInventory output.multiplicity period length + [period].count length = output.multiplicity length
      by_cases equal : period = length
      · rw [← equal]
        simp only [removeOrbitInventory, ite_true, List.count_cons_self, List.count_nil]
        omega
      · simp [removeOrbitInventory, equal]
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
      (sorted_mass_list_ordered _) (ggf_profile_word_ordered _)
      ((sorted_mass_list_permutation _).trans permutation)

end ReducibleFlow.Formal

