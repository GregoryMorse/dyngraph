module
public import DegreeEndpointNormalizedFrameCounts
public import GgfInverseSccModel

@[expose] public section

/-! Literal _shift_ci: initial {():0}, EVERY input row in order,
sorted((1,)+key), assignment (overwriting, not addition), and n*value*mult.
Canonical input keys make its assignment loop losslessly equal the full
mapped table; zero cells and insertion order are retained. -/
namespace ReducibleFlow.Formal

def shiftCiSourceKey (word : List Nat) : List Nat := sortedMassList (1 :: word)

def shiftCiDictionaryWrite (entry : List Nat × Int) : GgfWordTable → GgfWordTable
  | [] => [entry]
  | head :: tail => if head.fst = entry.fst then entry :: tail else head :: shiftCiDictionaryWrite entry tail

def shiftCiSourceSteps (row : Nat) (mult : Int) (input : GgfWordTable) : GgfWordTable :=
  input.map (fun entry => (shiftCiSourceKey entry.fst, (row : Int) * entry.snd * mult))

def shiftCiSourceRow (row : Nat) (mult : Int) (input : GgfWordTable) : GgfWordTable :=
  (shiftCiSourceSteps row mult input).foldl (fun dictionary entry => shiftCiDictionaryWrite entry dictionary) []

def shiftCiSourceLevels (input : List GgfWordTable) (mult : Int) : List GgfWordTable :=
  [([], 0)] :: input.zipIdx.map (fun indexed => shiftCiSourceRow (indexed.snd + 1) mult indexed.fst)

theorem shift_ci_dictionary_write_overwrite (entry : List Nat × Int) (tail : GgfWordTable) (oldValue : Int) :
    shiftCiDictionaryWrite entry ((entry.fst, oldValue) :: tail) = entry :: tail := by
  rw [shiftCiDictionaryWrite, ite_eq_left rfl]

theorem shift_ci_dictionary_write_fresh (entry : List Nat × Int) (dictionary : GgfWordTable)
    (fresh : entry.fst ∉ dictionary.map Prod.fst) :
    shiftCiDictionaryWrite entry dictionary = dictionary ++ [entry] := by
  induction dictionary with
  | nil => rfl
  | cons head tail ih =>
    have different : head.fst ≠ entry.fst := fun same => fresh (List.mem_cons.mpr (Or.inl same.symm))
    have absent : entry.fst ∉ tail.map Prod.fst := fun member => fresh (List.mem_cons.mpr (Or.inr member))
    rw [shiftCiDictionaryWrite, ite_eq_right different, ih absent]
    rfl

theorem shift_ci_assignment_loop_distinct (steps dictionary : GgfWordTable)
    (unique : (steps.map Prod.fst).Nodup)
    (fresh : ∀ entry, entry ∈ steps → entry.fst ∉ dictionary.map Prod.fst) :
    steps.foldl (fun current entry => shiftCiDictionaryWrite entry current) dictionary = dictionary ++ steps := by
  induction steps generalizing dictionary with
  | nil => simp only [List.foldl_nil, List.append_nil]
  | cons head tail ih =>
    have keys := List.nodup_cons.mp unique
    rw [List.foldl_cons, shift_ci_dictionary_write_fresh head dictionary (fresh head List.mem_cons_self)]
    have remaining : ∀ entry, entry ∈ tail → entry.fst ∉ (dictionary ++ [head]).map Prod.fst := by
      intro entry member present
      rw [List.map_append, List.mem_append] at present
      rcases present with before | last
      · exact fresh entry (List.mem_cons.mpr (Or.inr member)) before
      · have same : entry.fst = head.fst := List.mem_singleton.mp last
        exact keys.1 (List.mem_map.mpr ⟨entry, member, same⟩)
    rw [ih (dictionary ++ [head]) keys.2 remaining]
    simp only [List.append_assoc, List.singleton_append]

theorem shift_ci_key_injective_canonical (first second : List Nat)
    (firstCanonical : sortedMassList first = first) (secondCanonical : sortedMassList second = second)
    (same : shiftCiSourceKey first = shiftCiSourceKey second) : first = second := by
  change sortedMassList (1 :: first) = sortedMassList (1 :: second) at same
  have last := sorted_mass_list_permutation (1 :: second)
  rw [← same] at last
  have perm : (1 :: first).Perm (1 :: second) :=
    (sorted_mass_list_permutation (1 :: first)).symm.trans last
  have sorted := sorted_mass_permutation_equal (List.Perm.cons_inv perm)
  rw [firstCanonical, secondCanonical] at sorted
  exact sorted

theorem shift_ci_steps_keys_unique (row : Nat) (mult : Int) (input : GgfWordTable)
    (unique : (input.map Prod.fst).Nodup)
    (canonical : ∀ entry, entry ∈ input → sortedMassList entry.fst = entry.fst) :
    ((shiftCiSourceSteps row mult input).map Prod.fst).Nodup := by
  rw [shiftCiSourceSteps, List.map_map]
  change (input.map (shiftCiSourceKey ∘ Prod.fst)).Nodup
  rw [← List.map_map]
  apply nodup_map_on unique
  intro first firstMember second secondMember same
  obtain ⟨firstEntry, firstInside, firstSame⟩ := List.mem_map.mp firstMember
  obtain ⟨secondEntry, secondInside, secondSame⟩ := List.mem_map.mp secondMember
  exact shift_ci_key_injective_canonical first second
    (firstSame ▸ canonical firstEntry firstInside) (secondSame ▸ canonical secondEntry secondInside) same

theorem shift_ci_actual_assignment_row_complete (row : Nat) (mult : Int) (input : GgfWordTable)
    (unique : (input.map Prod.fst).Nodup)
    (canonical : ∀ entry, entry ∈ input → sortedMassList entry.fst = entry.fst) :
    shiftCiSourceRow row mult input = shiftCiSourceSteps row mult input := by
  exact shift_ci_assignment_loop_distinct (shiftCiSourceSteps row mult input) []
    (shift_ci_steps_keys_unique row mult input unique canonical) (fun _ _ => List.not_mem_nil)

theorem shift_ci_source_levels_length (input : List GgfWordTable) (mult : Int) :
    (shiftCiSourceLevels input mult).length = input.length + 1 := by
  simp only [shiftCiSourceLevels, List.length_cons, List.length_map, List.length_zipIdx]

theorem shift_ci_source_initial_dictionary (input : List GgfWordTable) (mult : Int) :
    (shiftCiSourceLevels input mult).getD 0 [] = [([], 0)] := rfl

theorem shift_ci_source_written_row (input : List GgfWordTable) (mult : Int) (row : Nat)
    (bounded : row < input.length) :
    (shiftCiSourceLevels input mult).getD (row + 1) [] = shiftCiSourceRow (row + 1) mult (input.getD row []) := by
  rw [shiftCiSourceLevels, List.getD_cons_succ]
  have present : row < (input.zipIdx.map (fun indexed => shiftCiSourceRow (indexed.snd + 1) mult indexed.fst)).length := by
    simpa only [List.length_map, List.length_zipIdx] using bounded
  rw [← List.getElem_eq_getD (h := present) [], List.getElem_map, List.getElem_zipIdx]
  simp only [Nat.zero_add]
  rw [← List.getElem_eq_getD (h := bounded) []]

theorem shift_ci_source_entire_row_lookup (row : Nat) (mult : Int) (input : GgfWordTable)
    (unique : (input.map Prod.fst).Nodup)
    (canonical : ∀ entry, entry ∈ input → sortedMassList entry.fst = entry.fst)
    (key : List Nat) (keyCanonical : sortedMassList key = key) :
    ggfDictionaryLookup (shiftCiSourceRow row mult input) (shiftCiSourceKey key) =
      (row : Int) * ggfDictionaryLookup input key * mult := by
  rw [shift_ci_actual_assignment_row_complete row mult input unique canonical,
    ggf_dictionary_lookup_model _ _ (shift_ci_steps_keys_unique row mult input unique canonical),
    ggf_dictionary_lookup_model input key unique]
  unfold weightedTableLookup weightedTableObservation shiftCiSourceSteps
  rw [List.map_map]
  have terms := congrArg List.sum (List.map_congr_left (l := input) (fun entry member => show
      ((row : Int) * entry.snd * mult) * (if shiftCiSourceKey entry.fst = shiftCiSourceKey key then (1 : Int) else 0) =
        (row : Int) * (entry.snd * (if entry.fst = key then (1 : Int) else 0)) * mult from by
    have equal : shiftCiSourceKey entry.fst = shiftCiSourceKey key ↔ entry.fst = key :=
      ⟨shift_ci_key_injective_canonical entry.fst key (canonical entry member) keyCanonical,
        congrArg shiftCiSourceKey⟩
    by_cases same : entry.fst = key
    · simp only [same, ite_true, Int.mul_one]
    · have lifted : shiftCiSourceKey entry.fst ≠ shiftCiSourceKey key := fun witness => same (equal.mp witness)
      simp only [same, lifted, ite_false, Int.mul_zero, Int.zero_mul]))
  exact terms.trans (by rw [sum_map_mul_right_integer, sum_map_mul_left_integer])

theorem shift_ci_source_no_unit_key_zero (row : Nat) (mult : Int) (input : GgfWordTable)
    (unique : (input.map Prod.fst).Nodup)
    (canonical : ∀ entry, entry ∈ input → sortedMassList entry.fst = entry.fst)
    (key : List Nat) (noUnit : 1 ∉ key) :
    ggfDictionaryLookup (shiftCiSourceRow row mult input) key = 0 := by
  rw [shift_ci_actual_assignment_row_complete row mult input unique canonical,
    ggf_dictionary_lookup_model _ _ (shift_ci_steps_keys_unique row mult input unique canonical)]
  apply ggf_dictionary_absent_weighted_zero
  intro present
  obtain ⟨entry, member, same⟩ := List.mem_map.mp present
  obtain ⟨original, _, equal⟩ := List.mem_map.mp member
  cases equal
  have included : 1 ∈ shiftCiSourceKey original.fst :=
    (sorted_mass_list_permutation (1 :: original.fst)).mem_iff.mpr List.mem_cons_self
  exact noUnit (same ▸ included)

end ReducibleFlow.Formal

