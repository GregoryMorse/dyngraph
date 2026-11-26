module
public import PrimitiveLogSourceSteps

@[expose] public section

/-! Terminating literal _prim_log append/cache execution, including the
seeded zero dictionary and all complete selectors and earlier accesses. -/
namespace ReducibleFlow.Formal

def primitiveLogSourcePrefix (input : List GgfWordTable) : Nat → List GgfWordTable
  | 0 => [[([], 0)]]
  | n + 1 =>
    let previous := primitiveLogSourcePrefix input n
    previous ++ [primitiveLogSourceLevel input previous (n + 1)]

def primitiveLogSource (input : List GgfWordTable) : List GgfWordTable :=
  primitiveLogSourcePrefix input (input.length - 1)

theorem primitive_log_source_prefix_length (input : List GgfWordTable) (n : Nat) :
    (primitiveLogSourcePrefix input n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [primitiveLogSourcePrefix, List.length_append, List.length_cons, List.length_nil, ih]

theorem primitive_log_source_length (input : List GgfWordTable) :
    (primitiveLogSource input).length = max 1 input.length := by
  rw [primitiveLogSource, primitive_log_source_prefix_length]
  omega

theorem primitive_log_source_prefix_succ_earlier (input : List GgfWordTable) (n row : Nat) (earlier : row ≤ n) :
    (primitiveLogSourcePrefix input (n + 1)).getD row [] = (primitiveLogSourcePrefix input n).getD row [] := by
  have bounded : row < (primitiveLogSourcePrefix input n).length := by
    rw [primitive_log_source_prefix_length]
    omega
  rw [primitiveLogSourcePrefix]
  rw [← List.getElem_eq_getD (h := by rw [List.length_append]; omega), ← List.getElem_eq_getD (h := bounded)]
  exact List.getElem_append_left bounded

theorem primitive_log_source_prefix_earlier_getter (input : List GgfWordTable) (n later row : Nat)
    (longEnough : n ≤ later) (earlier : row ≤ n) :
    (primitiveLogSourcePrefix input later).getD row [] = (primitiveLogSourcePrefix input n).getD row [] := by
  have extension (added : Nat) :
      (primitiveLogSourcePrefix input (n + added)).getD row [] = (primitiveLogSourcePrefix input n).getD row [] := by
    induction added with
    | zero => rfl
    | succ added ih =>
      rw [Nat.add_succ, primitive_log_source_prefix_succ_earlier input (n + added) row (by omega), ih]
  have stable := extension (later - n)
  rw [Nat.add_sub_of_le longEnough] at stable
  exact stable

theorem primitive_log_source_prefix_new_row (input : List GgfWordTable) (n : Nat) :
    (primitiveLogSourcePrefix input (n + 1)).getD (n + 1) [] =
      primitiveLogSourceLevel input (primitiveLogSourcePrefix input n) (n + 1) := by
  rw [primitiveLogSourcePrefix]
  change (((primitiveLogSourcePrefix input n ++
    [primitiveLogSourceLevel input (primitiveLogSourcePrefix input n) (n + 1)])[n + 1]?).getD []) = _
  rw [List.getElem?_append_right (by rw [primitive_log_source_prefix_length]; exact Nat.le_refl _),
    primitive_log_source_prefix_length, Nat.sub_self]
  rfl

theorem primitive_log_source_zero_row (input : List GgfWordTable) :
    (primitiveLogSource input).getD 0 [] = [([], 0)] :=
  primitive_log_source_prefix_earlier_getter input 0 (input.length - 1) 0 (Nat.zero_le _) (Nat.zero_le _)

theorem primitive_log_source_succ_row (input : List GgfWordTable) (n : Nat)
    (bounded : n + 1 < (primitiveLogSource input).length) :
    (primitiveLogSource input).getD (n + 1) [] =
      primitiveLogSourceLevel input (primitiveLogSourcePrefix input n) (n + 1) := by
  have bound : n + 1 ≤ input.length - 1 := by rw [primitive_log_source_length] at bounded; omega
  have stable := primitive_log_source_prefix_earlier_getter input (n + 1) (input.length - 1) (n + 1) bound (Nat.le_refl _)
  exact stable.trans (primitive_log_source_prefix_new_row input n)

theorem primitive_log_source_output_unique (input : List GgfWordTable)
    (inputUnique : ∀ row, row < input.length → ((input.getD row []).map Prod.fst).Nodup)
    (row : Nat) (bounded : row < (primitiveLogSource input).length) :
    (((primitiveLogSource input).getD row []).map Prod.fst).Nodup := by
  cases row with
  | zero => rw [primitive_log_source_zero_row]; simp
  | succ n =>
    rw [primitive_log_source_succ_row input n bounded]
    apply primitive_log_source_level_unique
    exact inputUnique (n + 1) (by rw [primitive_log_source_length] at bounded; omega)

theorem primitive_log_source_whole_cached_recurrence (input : List GgfWordTable) (n : Nat)
    (bounded : n + 1 < (primitiveLogSource input).length) :
    (primitiveLogSource input).getD (n + 1) [] =
      primitiveLogSourceLevel input (primitiveLogSource input) (n + 1) := by
  rw [primitive_log_source_succ_row input n bounded]
  apply primitive_log_source_level_earlier_dependencies
  intro row _ earlier
  have enough : n ≤ input.length - 1 := by rw [primitive_log_source_length] at bounded; omega
  exact (primitive_log_source_prefix_earlier_getter input n (input.length - 1) row enough (by omega)).symm

theorem primitive_log_source_complete_native_selector (input : List GgfWordTable)
    (inputUnique : ∀ row, row < input.length → ((input.getD row []).map Prod.fst).Nodup) (n : Nat)
    (bounded : n + 1 < (primitiveLogSource input).length) (key : List Nat) :
    ggfDictionaryLookup ((primitiveLogSource input).getD (n + 1) []) key =
      primitiveLogSourceCoefficient input (primitiveLogSource input) (n + 1) key := by
  rw [primitive_log_source_whole_cached_recurrence input n bounded]
  exact primitive_log_source_level_complete_lookup _ _ _ key
    (inputUnique (n + 1) (by rw [primitive_log_source_length] at bounded; omega))

theorem primitive_log_source_effective_read_bounds (input : List GgfWordTable) (n : Nat)
    (bounded : n + 1 < (primitiveLogSource input).length) (index : Fin n) :
    index.val + 1 < input.length ∧
      n + 1 - (index.val + 1) < (primitiveLogSourcePrefix input n).length := by
  rw [primitive_log_source_length] at bounded
  rw [primitive_log_source_prefix_length]
  have within := index.isLt
  omega

end ReducibleFlow.Formal

