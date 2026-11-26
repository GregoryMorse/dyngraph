module
public import StandaloneLabeledCfgElectionOutput
public import FiniteWeightedTableSupport

@[expose] public section

/-! Literal scalar-key dictionary get(default0) and ASSIGNMENT writes for
the public G2/G3 loops. Their subtracting updates are proved equivalent to
the existing additive table operator; unique keys identify actual getters. -/
namespace ReducibleFlow.Formal
variable {K : Type} [DecidableEq K]

def standaloneCfgDictionaryRead (table : FiniteWeightedTable K) (key : K) : Int :=
  match table with
  | [] => 0
  | head :: tail => if head.fst = key then head.snd else standaloneCfgDictionaryRead tail key

def standaloneCfgDictionaryWrite (entry : K × Int) : FiniteWeightedTable K → FiniteWeightedTable K
  | [] => [entry]
  | head :: tail => if head.fst = entry.fst then (head.fst, entry.snd) :: tail
      else head :: standaloneCfgDictionaryWrite entry tail

theorem standalone_cfg_dictionary_assignment_as_increment (table : FiniteWeightedTable K)
    (key : K) (delta : Int) :
    standaloneCfgDictionaryWrite (key, standaloneCfgDictionaryRead table key + delta) table =
      weightedTableInsert (key, delta) table := by
  induction table with
  | nil => simp only [standaloneCfgDictionaryRead, standaloneCfgDictionaryWrite, weightedTableInsert, Int.zero_add]
  | cons head tail ih =>
    by_cases same : head.fst = key
    · simp only [standaloneCfgDictionaryRead, standaloneCfgDictionaryWrite, weightedTableInsert, ite_eq_left same]
    · simp only [standaloneCfgDictionaryRead, standaloneCfgDictionaryWrite, weightedTableInsert, ite_eq_right same]
      rw [ih]

theorem standalone_cfg_dictionary_write_keys (entry : K × Int) (table : FiniteWeightedTable K) :
    (standaloneCfgDictionaryWrite entry table).map Prod.fst =
      (weightedTableInsert entry table).map Prod.fst := by
  induction table with
  | nil => rfl
  | cons head tail ih =>
    by_cases same : head.fst = entry.fst
    · simp only [standaloneCfgDictionaryWrite, weightedTableInsert, ite_eq_left same, List.map_cons]
    · simp only [standaloneCfgDictionaryWrite, weightedTableInsert, ite_eq_right same, List.map_cons, ih]

theorem standalone_cfg_dictionary_write_unique (entry : K × Int) (table : FiniteWeightedTable K)
    (unique : (table.map Prod.fst).Nodup) : ((standaloneCfgDictionaryWrite entry table).map Prod.fst).Nodup := by
  rw [standalone_cfg_dictionary_write_keys]
  induction table with
  | nil => simp only [weightedTableInsert, List.map_cons, List.map_nil, List.nodup_cons,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self]
  | cons head tail ih =>
    have old := List.nodup_cons.mp unique
    by_cases same : head.fst = entry.fst
    · rw [weightedTableInsert, ite_eq_left same]
      exact unique
    · rw [weightedTableInsert, ite_eq_right same]
      apply List.nodup_cons.mpr
      constructor
      · intro member
        obtain ⟨added, present, equal⟩ := List.mem_map.mp member
        have keys := weighted_table_insert_preserves_key_property entry tail (fun key => key ≠ head.fst)
          (Ne.symm same) (fun previous inside different => old.1 (List.mem_map.mpr ⟨previous, inside, different⟩))
        exact keys added present equal
      · exact ih old.2

theorem standalone_cfg_dictionary_read_whole_lookup (table : FiniteWeightedTable K)
    (unique : (table.map Prod.fst).Nodup) (key : K) :
    standaloneCfgDictionaryRead table key = weightedTableLookup table key := by
  induction table with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨fresh, remaining⟩ := List.nodup_cons.mp unique
    by_cases same : head.fst = key
    · have zero : weightedTableLookup tail key = 0 := by
        unfold weightedTableLookup weightedTableObservation
        have terms : tail.map (fun entry => entry.snd * (if entry.fst = key then (1 : Int) else 0)) = tail.map (fun _ => 0) := by
          apply List.map_congr_left
          intro entry member
          have different : entry.fst ≠ key := by
            intro equal
            exact fresh (List.mem_map.mpr ⟨entry, member, equal.trans same.symm⟩)
          rw [ite_eq_right different, Int.mul_zero]
        rw [terms, sum_map_zero_integer]
      simp only [standaloneCfgDictionaryRead, weightedTableLookup, weightedTableObservation, List.map_cons, List.sum_cons]
      change (if head.fst = key then head.snd else _) = head.snd * (if head.fst = key then 1 else 0) + weightedTableLookup tail key
      rw [ite_eq_left same, ite_eq_left same, Int.mul_one, zero, Int.add_zero]
    · change (if head.fst = key then head.snd else standaloneCfgDictionaryRead tail key) =
        head.snd * (if head.fst = key then 1 else 0) + weightedTableLookup tail key
      rw [ite_eq_right same, ite_eq_right same, Int.mul_zero, Int.zero_add, ih remaining]

theorem standalone_cfg_dictionary_literal_subtract_lookup (table : FiniteWeightedTable K)
    (key target : K) (delta : Int) :
    weightedTableLookup (standaloneCfgDictionaryWrite
      (key, standaloneCfgDictionaryRead table key - delta) table) target =
      weightedTableLookup table target - delta * (if key = target then 1 else 0) := by
  rw [Int.sub_eq_add_neg, standalone_cfg_dictionary_assignment_as_increment, weighted_table_insert_lookup]
  by_cases same : key = target
  · simp only [same, ite_true, Int.mul_one, Int.sub_eq_add_neg]
  · simp only [same, ite_false, Int.mul_zero, Int.sub_eq_add_neg, Int.neg_zero]

theorem standalone_cfg_dictionary_write_fresh (entry : K × Int) (table : FiniteWeightedTable K)
    (fresh : entry.fst ∉ table.map Prod.fst) : standaloneCfgDictionaryWrite entry table = table ++ [entry] := by
  induction table with
  | nil => rfl
  | cons head tail ih =>
    have different : head.fst ≠ entry.fst := by
      intro same
      exact fresh (List.mem_cons.mpr (Or.inl same.symm))
    have remaining : entry.fst ∉ tail.map Prod.fst := fun member => fresh (List.mem_cons.mpr (Or.inr member))
    rw [standaloneCfgDictionaryWrite, ite_eq_right different, ih remaining]
    rfl

theorem standalone_cfg_dictionary_fresh_assignment_loop (entries table : FiniteWeightedTable K)
    (unique : (entries.map Prod.fst).Nodup)
    (fresh : ∀ entry ∈ entries, entry.fst ∉ table.map Prod.fst) :
    entries.foldl (fun out entry => standaloneCfgDictionaryWrite entry out) table = table ++ entries := by
  induction entries generalizing table with
  | nil => simp only [List.foldl_nil, List.append_nil]
  | cons head tail ih =>
    obtain ⟨distinct, remaining⟩ := List.nodup_cons.mp unique
    rw [List.foldl_cons, standalone_cfg_dictionary_write_fresh head table (fresh head List.mem_cons_self)]
    rw [ih (table ++ [head]) remaining (by
      intro entry member
      rw [List.map_append, List.mem_append]
      rintro (old | new)
      · exact fresh entry (List.mem_cons.mpr (Or.inr member)) old
      · have same : entry.fst = head.fst := List.mem_singleton.mp new
        exact distinct (List.mem_map.mpr ⟨entry, member, same⟩))]
    exact List.append_assoc table [head] tail

theorem standalone_cfg_dictionary_subtraction_loop_lookup (entries table : FiniteWeightedTable K) (key : K) :
    weightedTableLookup (entries.foldl (fun out entry => standaloneCfgDictionaryWrite
      (entry.fst, standaloneCfgDictionaryRead out entry.fst - entry.snd) out) table) key =
      weightedTableLookup table key - weightedTableLookup entries key := by
  induction entries generalizing table with
  | nil => simp only [List.foldl_nil, weightedTableLookup, weightedTableObservation, List.map_nil, List.sum_nil, Int.sub_zero]
  | cons head tail ih =>
    rw [List.foldl_cons, ih, standalone_cfg_dictionary_literal_subtract_lookup]
    change weightedTableLookup table key - head.snd * (if head.fst = key then 1 else 0) - weightedTableLookup tail key =
      weightedTableLookup table key - (head.snd * (if head.fst = key then 1 else 0) + weightedTableLookup tail key)
    omega

theorem standalone_cfg_dictionary_subtraction_loop_unique (entries table : FiniteWeightedTable K)
    (unique : (table.map Prod.fst).Nodup) :
    ((entries.foldl (fun out entry => standaloneCfgDictionaryWrite
      (entry.fst, standaloneCfgDictionaryRead out entry.fst - entry.snd) out) table).map Prod.fst).Nodup := by
  induction entries generalizing table with
  | nil => exact unique
  | cons head tail ih => exact ih _ (standalone_cfg_dictionary_write_unique _ table unique)

end ReducibleFlow.Formal

