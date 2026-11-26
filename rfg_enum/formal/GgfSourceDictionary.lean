module
public import FiniteWeightedTableSupport

@[expose] public section

/-! Literal first-key additive updates for the source's signed tuple
dictionary. Zero cells are retained and all repeated contributions add. -/
namespace ReducibleFlow.Formal

abbrev GgfWordTable := FiniteWeightedTable (List Nat)

def ggfDictionaryAccumulate (steps : GgfWordTable) (dictionary : GgfWordTable) : GgfWordTable :=
  steps.foldl (fun current entry => weightedTableInsert entry current) dictionary

theorem ggf_dictionary_accumulate_observation (steps dictionary : GgfWordTable) (observe : List Nat → Int) :
    weightedTableObservation (ggfDictionaryAccumulate steps dictionary) observe =
      weightedTableObservation dictionary observe + weightedTableObservation steps observe := by
  induction steps generalizing dictionary with
  | nil => simp only [ggfDictionaryAccumulate, List.foldl_nil, weightedTableObservation, List.map_nil, List.sum_nil, Int.add_zero]
  | cons entry steps ih =>
    change weightedTableObservation (ggfDictionaryAccumulate steps (weightedTableInsert entry dictionary)) observe = _
    rw [ih, weighted_table_insert_observation]
    change weightedTableObservation dictionary observe + entry.snd * observe entry.fst +
      weightedTableObservation steps observe = weightedTableObservation dictionary observe +
        (entry.snd * observe entry.fst + weightedTableObservation steps observe)
    exact Int.add_assoc _ _ _

theorem ggf_dictionary_insert_unique (added : List Nat × Int) (dictionary : GgfWordTable)
    (unique : (dictionary.map Prod.fst).Nodup) :
    ((weightedTableInsert added dictionary).map Prod.fst).Nodup := by
  induction dictionary with
  | nil => simp only [weightedTableInsert, List.map_cons, List.map_nil, List.nodup_cons,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self]
  | cons head tail ih =>
    have old := List.nodup_cons.mp unique
    by_cases same : head.fst = added.fst
    · rw [weightedTableInsert, ite_eq_left same]
      exact unique
    · rw [weightedTableInsert, ite_eq_right same]
      apply List.nodup_cons.mpr
      constructor
      · intro member
        obtain ⟨entry, present, equal⟩ := List.mem_map.mp member
        have keys := weighted_table_insert_preserves_key_property added tail (fun key => key ≠ head.fst)
          (Ne.symm same) (fun previous inside different => old.1 (List.mem_map.mpr ⟨previous, inside, different⟩))
        exact keys entry present equal
      · exact ih old.2

theorem ggf_dictionary_accumulate_unique (steps dictionary : GgfWordTable)
    (unique : (dictionary.map Prod.fst).Nodup) :
    ((ggfDictionaryAccumulate steps dictionary).map Prod.fst).Nodup := by
  induction steps generalizing dictionary with
  | nil => exact unique
  | cons entry steps ih => exact ih _ (ggf_dictionary_insert_unique entry dictionary unique)

def ggfDictionaryLookup (dictionary : GgfWordTable) (key : List Nat) : Int :=
  (dictionary.lookup key).getD 0

theorem ggf_dictionary_absent_weighted_zero (dictionary : GgfWordTable) (key : List Nat)
    (absent : key ∉ dictionary.map Prod.fst) : weightedTableLookup dictionary key = 0 := by
  unfold weightedTableLookup weightedTableObservation
  have zero : dictionary.map (fun entry => entry.snd * (if entry.fst = key then (1 : Int) else 0)) =
      dictionary.map (fun _ => (0 : Int)) := by
    apply List.map_congr_left
    intro entry member
    have different : entry.fst ≠ key := fun same => absent (same ▸ List.mem_map.mpr ⟨entry, member, rfl⟩)
    rw [ite_eq_right different, Int.mul_zero]
  rw [zero]
  exact sum_map_zero_integer _

theorem ggf_dictionary_lookup_model (dictionary : GgfWordTable) (key : List Nat)
    (unique : (dictionary.map Prod.fst).Nodup) :
    ggfDictionaryLookup dictionary key = weightedTableLookup dictionary key := by
  induction dictionary with
  | nil => rfl
  | cons entry tail ih =>
    have old := List.nodup_cons.mp unique
    by_cases same : entry.fst = key
    · have absent : key ∉ tail.map Prod.fst := same ▸ old.1
      have zero := ggf_dictionary_absent_weighted_zero tail key absent
      unfold ggfDictionaryLookup
      rw [List.lookup_cons]
      have hit : (key == entry.fst) = true := beq_iff_eq.mpr same.symm
      rw [hit, Option.getD_some]
      change entry.snd = entry.snd * (if entry.fst = key then 1 else 0) + weightedTableLookup tail key
      rw [ite_eq_left same, Int.mul_one, zero, Int.add_zero]
    · unfold ggfDictionaryLookup
      rw [List.lookup_cons]
      have miss : (key == entry.fst) = false := Bool.eq_false_iff.mpr (fun hit => same (beq_iff_eq.mp hit).symm)
      rw [miss]
      change ggfDictionaryLookup tail key = entry.snd * (if entry.fst = key then 1 else 0) + weightedTableLookup tail key
      rw [ite_eq_right same, Int.mul_zero, Int.zero_add]
      exact ih old.2

theorem ggf_dictionary_complete_lookup (steps : GgfWordTable) (key : List Nat) :
    ggfDictionaryLookup (ggfDictionaryAccumulate steps []) key = weightedTableLookup steps key := by
  rw [ggf_dictionary_lookup_model _ key (ggf_dictionary_accumulate_unique steps [] List.nodup_nil)]
  exact (ggf_dictionary_accumulate_observation steps [] _).trans (Int.zero_add _)

end ReducibleFlow.Formal

