module
public import StrongLogCiDivisorInterface

@[expose] public section

/-! Literal _neg_ci map over EVERY dictionary cell and level, preserving
all keys/zero cells/default lookups. No counting correctness premise. -/
namespace ReducibleFlow.Formal

def negCiSourceTable (table : GgfWordTable) : GgfWordTable := table.map (fun entry => (entry.fst, -entry.snd))

def negCiSource (input : List GgfWordTable) : List GgfWordTable := input.map negCiSourceTable

theorem neg_ci_source_table_keys (table : GgfWordTable) :
    (negCiSourceTable table).map Prod.fst = table.map Prod.fst := by
  rw [negCiSourceTable, List.map_map]
  rfl

theorem neg_ci_source_table_unique (table : GgfWordTable) (unique : (table.map Prod.fst).Nodup) :
    ((negCiSourceTable table).map Prod.fst).Nodup := by rw [neg_ci_source_table_keys]; exact unique

theorem neg_ci_source_table_whole_lookup (table : GgfWordTable) (key : List Nat)
    (unique : (table.map Prod.fst).Nodup) :
    ggfDictionaryLookup (negCiSourceTable table) key = -ggfDictionaryLookup table key := by
  rw [ggf_dictionary_lookup_model _ key (neg_ci_source_table_unique table unique),
    ggf_dictionary_lookup_model table key unique]
  unfold weightedTableLookup weightedTableObservation negCiSourceTable
  rw [List.map_map, ← sum_map_neg_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  change (-entry.snd) * (if entry.fst = key then 1 else 0) = -(entry.snd * (if entry.fst = key then 1 else 0))
  exact Int.neg_mul _ _

theorem neg_ci_source_length (input : List GgfWordTable) : (negCiSource input).length = input.length := List.length_map _

theorem neg_ci_source_complete_row (input : List GgfWordTable) (row : Nat) :
    (negCiSource input).getD row [] = negCiSourceTable (input.getD row []) := by
  change (((input.map negCiSourceTable)[row]?).getD []) = negCiSourceTable ((input[row]?).getD [])
  rw [List.getElem?_map]
  cases input[row]? <;> rfl

end ReducibleFlow.Formal

