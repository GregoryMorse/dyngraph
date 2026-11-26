module
public import StrongProfileMobiusInversion
public import NegCiSourcePort

@[expose] public section

/-! COMPLETE genuine native Strong cycle-index class counts on actual
_inv_ggf(D), _prim_log, _log_ci and literal _neg_ci. All positive orders,
full permutations/BOTH loops and unsupported/empty zero cells covered. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def strongCiSource (loops : Bool) (bound : Nat) : List GgfWordTable := negCiSource (strongLogCiSource loops bound)

def strongCiSourceQuery (loops : Bool) (bound row : Nat) (key : List Nat) : Nat :=
  (ggfDictionaryLookup ((strongCiSource loops bound).getD row []) key).toNat

theorem strong_ci_source_length (loops : Bool) (bound : Nat) : (strongCiSource loops bound).length = bound + 1 := by
  rw [strongCiSource, neg_ci_source_length, strong_log_ci_source_length]

theorem strong_ci_source_output_unique (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    (((strongCiSource loops bound).getD row []).map Prod.fst).Nodup := by
  rw [strongCiSource, neg_ci_source_complete_row]
  exact neg_ci_source_table_unique _ (strong_log_ci_source_output_unique loops bound row bounded)

theorem strong_log_ci_source_actual_strong_profile (loops : Bool) (bound row : Nat) (positive : 0 < row)
    (bounded : row < bound + 1) (output : CyclePartition row) :
    ggfDictionaryLookup ((strongLogCiSource loops bound).getD row [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output)) =
      -actualStrongClassCoefficient loops (cyclePartitionNumericProfile row output) := by
  cases row with
  | zero => omega
  | succ n =>
    rw [strong_log_ci_source_whole_profile_divisor_getter loops bound n bounded output]
    have actual := actual_strong_whole_profile_mobius_inversion loops (cyclePartitionNumericProfile (n + 1) output)
      (by rw [cycle_partition_numeric_profile_weight]; omega)
    rw [cycle_partition_numeric_profile_weight] at actual
    exact actual

theorem strong_ci_source_actual_profile_getter (loops : Bool) (bound row : Nat) (positive : 0 < row)
    (bounded : row < bound + 1) (output : CyclePartition row) :
    ggfDictionaryLookup ((strongCiSource loops bound).getD row [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output)) =
      actualStrongClassCoefficient loops (cyclePartitionNumericProfile row output) := by
  rw [strongCiSource, neg_ci_source_complete_row,
    neg_ci_source_table_whole_lookup _ _ (strong_log_ci_source_output_unique loops bound row bounded),
    strong_log_ci_source_actual_strong_profile loops bound row positive bounded output, Int.neg_neg]

theorem strong_ci_source_actual_profile_natural_query (loops : Bool) (bound row : Nat) (positive : 0 < row)
    (bounded : row < bound + 1) (output : CyclePartition row) :
    strongCiSourceQuery loops bound row (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output)) =
      arithmeticCycleClassWeight (cyclePartitionNumericProfile row output) *
        actualStrongProfileCount loops (cyclePartitionNumericProfile row output) := by
  rw [strongCiSourceQuery, strong_ci_source_actual_profile_getter loops bound row positive bounded output,
    actualStrongClassCoefficient, Int.toNat_natCast]

theorem strong_ci_source_whole_literal_graph_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (bound : Nat) (positive : 0 < vertices.elements.length) (bounded : vertices.elements.length < bound + 1)
    (output : CyclePartition vertices.elements.length)
    (inventory : PermutationOrbitInventory vertices permutation = output.val) :
    strongCiSourceQuery loops bound vertices.elements.length
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output)) =
      arithmeticCycleClassWeight (cyclePartitionNumericProfile vertices.elements.length output) *
        finiteCardinality ⟨strongSetInvariantAtomListing vertices permutation loops⟩ := by
  rw [strong_ci_source_actual_profile_natural_query loops bound vertices.elements.length positive bounded output,
    actual_strong_profile_count_model vertices permutation loops (cyclePartitionNumericProfile vertices.elements.length output) inventory]

theorem strong_ci_source_whole_unsupported_key_zero (loops : Bool) (bound row : Nat) (positive : 0 < row)
    (bounded : row < bound + 1) (key : List Nat)
    (unsupported : ∀ output : CyclePartition row,
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output) ≠ key) :
    ggfDictionaryLookup ((strongCiSource loops bound).getD row []) key = 0 := by
  rw [strongCiSource, neg_ci_source_complete_row,
    neg_ci_source_table_whole_lookup _ _ (strong_log_ci_source_output_unique loops bound row bounded)]
  cases row with
  | zero => omega
  | succ n => rw [strong_log_ci_source_whole_unsupported_key_zero loops bound n bounded key unsupported, Int.neg_zero]

theorem strong_ci_source_empty_native_getter (loops : Bool) (bound : Nat) (key : List Nat) :
    ggfDictionaryLookup ((strongCiSource loops bound).getD 0 []) key = 0 := by
  rw [strongCiSource, neg_ci_source_complete_row,
    neg_ci_source_table_whole_lookup _ _ (strong_log_ci_source_output_unique loops bound 0 (by omega)),
    strong_log_ci_source_empty_native_getter, Int.neg_zero]

theorem strong_ci_source_every_key_nonnegative (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) (key : List Nat) :
    0 ≤ ggfDictionaryLookup ((strongCiSource loops bound).getD row []) key := by
  classical
  cases row with
  | zero => rw [strong_ci_source_empty_native_getter]; exact Int.le_refl _
  | succ n =>
    by_cases represented : ∃ output : CyclePartition (n + 1),
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n + 1) output) = key
    · obtain ⟨output, same⟩ := represented
      rw [← same, strong_ci_source_actual_profile_getter loops bound (n + 1) (Nat.zero_lt_succ _) bounded output]
      exact Int.natCast_nonneg _
    · rw [strong_ci_source_whole_unsupported_key_zero loops bound (n + 1) (Nat.zero_lt_succ _) bounded key
        (fun output same => represented ⟨output, same⟩)]
      exact Int.le_refl _

end ReducibleFlow.Formal

