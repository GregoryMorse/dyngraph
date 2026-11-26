module
public import LogCiSourceSteps

@[expose] public section

/-! Literal _log_ci: compute the already-proved primitive table once,
seed the empty zero row, and append every independent divisor dictionary. -/
namespace ReducibleFlow.Formal

def logCiSourcePrefix (primitive : List GgfWordTable) : Nat → List GgfWordTable
  | 0 => [[([], 0)]]
  | n + 1 => logCiSourcePrefix primitive n ++ [logCiSourceLevel primitive (n + 1)]

def logCiSource (input : List GgfWordTable) : List GgfWordTable :=
  logCiSourcePrefix (primitiveLogSource input) (input.length - 1)

theorem log_ci_source_prefix_length (primitive : List GgfWordTable) (n : Nat) :
    (logCiSourcePrefix primitive n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [logCiSourcePrefix, List.length_append, List.length_cons, List.length_nil, ih]

theorem log_ci_source_length (input : List GgfWordTable) :
    (logCiSource input).length = max 1 input.length := by
  rw [logCiSource, log_ci_source_prefix_length]
  omega

theorem log_ci_source_prefix_succ_earlier (primitive : List GgfWordTable) (n row : Nat) (earlier : row ≤ n) :
    (logCiSourcePrefix primitive (n + 1)).getD row [] = (logCiSourcePrefix primitive n).getD row [] := by
  have bounded : row < (logCiSourcePrefix primitive n).length := by
    rw [log_ci_source_prefix_length]
    omega
  rw [logCiSourcePrefix]
  rw [← List.getElem_eq_getD (h := by rw [List.length_append]; omega), ← List.getElem_eq_getD (h := bounded)]
  exact List.getElem_append_left bounded

theorem log_ci_source_prefix_earlier_getter (primitive : List GgfWordTable) (n later row : Nat)
    (longEnough : n ≤ later) (earlier : row ≤ n) :
    (logCiSourcePrefix primitive later).getD row [] = (logCiSourcePrefix primitive n).getD row [] := by
  have extension (added : Nat) :
      (logCiSourcePrefix primitive (n + added)).getD row [] = (logCiSourcePrefix primitive n).getD row [] := by
    induction added with
    | zero => rfl
    | succ added ih =>
      rw [Nat.add_succ, log_ci_source_prefix_succ_earlier primitive (n + added) row (by omega), ih]
  have stable := extension (later - n)
  rw [Nat.add_sub_of_le longEnough] at stable
  exact stable

theorem log_ci_source_prefix_new_row (primitive : List GgfWordTable) (n : Nat) :
    (logCiSourcePrefix primitive (n + 1)).getD (n + 1) [] = logCiSourceLevel primitive (n + 1) := by
  rw [logCiSourcePrefix]
  change (((logCiSourcePrefix primitive n ++ [logCiSourceLevel primitive (n + 1)])[n + 1]?).getD []) = _
  rw [List.getElem?_append_right (by rw [log_ci_source_prefix_length]; exact Nat.le_refl _),
    log_ci_source_prefix_length, Nat.sub_self]
  rfl

theorem log_ci_source_zero_row (input : List GgfWordTable) :
    (logCiSource input).getD 0 [] = [([], 0)] :=
  log_ci_source_prefix_earlier_getter (primitiveLogSource input) 0 (input.length - 1) 0 (Nat.zero_le _) (Nat.zero_le _)

theorem log_ci_source_positive_row (input : List GgfWordTable) (n : Nat)
    (bounded : n + 1 < (logCiSource input).length) :
    (logCiSource input).getD (n + 1) [] = logCiSourceLevel (primitiveLogSource input) (n + 1) := by
  have bound : n + 1 ≤ input.length - 1 := by rw [log_ci_source_length] at bounded; omega
  have stable := log_ci_source_prefix_earlier_getter (primitiveLogSource input)
    (n + 1) (input.length - 1) (n + 1) bound (Nat.le_refl _)
  exact stable.trans (log_ci_source_prefix_new_row (primitiveLogSource input) n)

theorem log_ci_source_output_unique (input : List GgfWordTable) (row : Nat)
    (bounded : row < (logCiSource input).length) :
    (((logCiSource input).getD row []).map Prod.fst).Nodup := by
  cases row with
  | zero => rw [log_ci_source_zero_row]; simp
  | succ n => rw [log_ci_source_positive_row input n bounded]; exact log_ci_source_level_unique _ _

theorem log_ci_source_complete_native_selector (input : List GgfWordTable) (n : Nat)
    (bounded : n + 1 < (logCiSource input).length) (key : List Nat) :
    ggfDictionaryLookup ((logCiSource input).getD (n + 1) []) key =
      logCiSourceCoefficient (primitiveLogSource input) (n + 1) key := by
  rw [log_ci_source_positive_row input n bounded]
  exact log_ci_source_level_complete_lookup _ _ key

theorem log_ci_source_effective_read_bounds (input : List GgfWordTable) (n : Nat)
    (bounded : n + 1 < (logCiSource input).length) (index : Fin (n + 1))
    (divides : (n + 1) % (index.val + 1) = 0) :
    0 < (n + 1) / (index.val + 1) ∧
      (n + 1) / (index.val + 1) < (primitiveLogSource input).length := by
  have bounds := log_ci_source_divisor_read_bounds (n + 1) index divides
  rw [log_ci_source_length] at bounded
  rw [primitive_log_source_length]
  omega

end ReducibleFlow.Formal

