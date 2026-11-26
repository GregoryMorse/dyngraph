module
public import StrongCiSourceCounts

@[expose] public section

/-! Literal PointCIData and the ordered-distinct-fixed-point factor in
_doubly_pointed. Every dictionary cell/zero/key/cache row is retained. -/
namespace ReducibleFlow.Formal

def ciSourceMarkTable (factor : List Nat → Nat) (table : GgfWordTable) : GgfWordTable :=
  table.map (fun entry => (entry.fst, entry.snd * (factor entry.fst : Int)))

def ciSourceMark (factor : List Nat → Nat) (input : List GgfWordTable) : List GgfWordTable :=
  input.map (ciSourceMarkTable factor)

def pointCiSource (input : List GgfWordTable) : List GgfWordTable :=
  ciSourceMark (fun key => key.count 1) input

def doublePointCiSource (input : List GgfWordTable) : List GgfWordTable :=
  ciSourceMark (fun key => key.count 1 * (key.count 1 - 1)) input

theorem ci_source_mark_table_keys (factor : List Nat → Nat) (table : GgfWordTable) :
    (ciSourceMarkTable factor table).map Prod.fst = table.map Prod.fst := by
  rw [ciSourceMarkTable, List.map_map]
  rfl

theorem ci_source_mark_table_unique (factor : List Nat → Nat) (table : GgfWordTable)
    (unique : (table.map Prod.fst).Nodup) :
    ((ciSourceMarkTable factor table).map Prod.fst).Nodup := by
  rw [ci_source_mark_table_keys]
  exact unique

theorem ci_source_mark_table_whole_lookup (factor : List Nat → Nat) (table : GgfWordTable)
    (key : List Nat) (unique : (table.map Prod.fst).Nodup) :
    ggfDictionaryLookup (ciSourceMarkTable factor table) key =
      ggfDictionaryLookup table key * (factor key : Int) := by
  rw [ggf_dictionary_lookup_model _ key (ci_source_mark_table_unique factor table unique),
    ggf_dictionary_lookup_model table key unique]
  unfold weightedTableLookup weightedTableObservation ciSourceMarkTable
  rw [List.map_map, ← sum_map_mul_right_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  change entry.snd * (factor entry.fst : Int) * (if entry.fst = key then 1 else 0) =
    entry.snd * (if entry.fst = key then 1 else 0) * (factor key : Int)
  by_cases same : entry.fst = key
  · rw [same, ite_eq_left rfl, Int.mul_one, Int.mul_one]
  · rw [ite_eq_right same, Int.mul_zero, Int.mul_zero, Int.zero_mul]

theorem ci_source_mark_length (factor : List Nat → Nat) (input : List GgfWordTable) :
    (ciSourceMark factor input).length = input.length := List.length_map _

theorem ci_source_mark_complete_row (factor : List Nat → Nat) (input : List GgfWordTable) (row : Nat) :
    (ciSourceMark factor input).getD row [] = ciSourceMarkTable factor (input.getD row []) := by
  change (((input.map (ciSourceMarkTable factor))[row]?).getD []) =
    ciSourceMarkTable factor ((input[row]?).getD [])
  rw [List.getElem?_map]
  cases input[row]? <;> rfl

theorem point_ci_source_whole_getter (input : List GgfWordTable) (row : Nat) (key : List Nat)
    (unique : ((input.getD row []).map Prod.fst).Nodup) :
    ggfDictionaryLookup ((pointCiSource input).getD row []) key =
      ggfDictionaryLookup (input.getD row []) key * (key.count 1 : Int) := by
  rw [pointCiSource, ci_source_mark_complete_row, ci_source_mark_table_whole_lookup _ _ _ unique]

theorem double_point_ci_source_whole_getter (input : List GgfWordTable) (row : Nat) (key : List Nat)
    (unique : ((input.getD row []).map Prod.fst).Nodup) :
    ggfDictionaryLookup ((doublePointCiSource input).getD row []) key =
      ggfDictionaryLookup (input.getD row []) key * (key.count 1 : Int) * (key.count 1 - 1 : Nat) := by
  rw [doublePointCiSource, ci_source_mark_complete_row, ci_source_mark_table_whole_lookup _ _ _ unique]
  simp only [Int.natCast_mul, Int.mul_assoc]

theorem ci_source_mark_table_weighted_lookup (factor : List Nat → Nat) (table : GgfWordTable) (key : List Nat) :
    weightedTableLookup (ciSourceMarkTable factor table) key = weightedTableLookup table key * (factor key : Int) := by
  unfold weightedTableLookup weightedTableObservation ciSourceMarkTable
  rw [List.map_map, ← sum_map_mul_right_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  change entry.snd * (factor entry.fst : Int) * (if entry.fst = key then 1 else 0) =
    entry.snd * (if entry.fst = key then 1 else 0) * (factor key : Int)
  by_cases same : entry.fst = key
  · rw [same, ite_eq_left rfl, Int.mul_one, Int.mul_one]
  · rw [ite_eq_right same, Int.mul_zero, Int.mul_zero, Int.zero_mul]

theorem double_point_ci_source_literal_signed_factor (value : Int) (fixedCount : Nat) :
    value * (fixedCount * (fixedCount - 1) : Nat) = value * (fixedCount : Int) * ((fixedCount : Int) - 1) := by
  by_cases empty : fixedCount = 0
  · subst fixedCount
    simp only [Nat.zero_mul, Int.natCast_zero, Int.mul_zero, Int.zero_mul]
  · rw [Int.natCast_mul, Int.natCast_sub (Nat.one_le_iff_ne_zero.mpr empty), Int.natCast_one, Int.mul_assoc]

theorem double_point_ci_source_literal_rows (input : List GgfWordTable) :
    doublePointCiSource input = input.map (fun table => table.map (fun entry =>
      (entry.fst, entry.snd * (entry.fst.count 1 : Int) * ((entry.fst.count 1 : Int) - 1)))) := by
  unfold doublePointCiSource ciSourceMark ciSourceMarkTable
  apply List.map_congr_left
  intro table _
  apply List.map_congr_left
  intro entry _
  exact congrArg (fun value => (entry.fst, value)) (double_point_ci_source_literal_signed_factor entry.snd (entry.fst.count 1))

end ReducibleFlow.Formal

