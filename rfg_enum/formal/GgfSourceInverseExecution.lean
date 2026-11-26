module
public import GgfSourceInverseSteps

@[expose] public section

/-! Terminating actual _inv_ggf bottom-up execution. Each row appends
one dictionary, every effective lookup is earlier, and all cached rows
and selectors agree with the complete signed recurrence. -/
namespace ReducibleFlow.Formal

def ggfSourceInversePrefix (blocks : List GgfWordTable) : Nat → List GgfWordTable
  | 0 => [[([], 1)]]
  | n + 1 =>
    let previous := ggfSourceInversePrefix blocks n
    previous ++ [ggfSourceInverseLevel blocks previous (n + 1)]

def ggfSourceInverse (blocks : List GgfWordTable) : List GgfWordTable :=
  ggfSourceInversePrefix blocks (blocks.length - 1)

theorem ggf_source_inverse_prefix_length (blocks : List GgfWordTable) (n : Nat) :
    (ggfSourceInversePrefix blocks n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ggfSourceInversePrefix, List.length_append, List.length_cons, List.length_nil, ih]

theorem ggf_source_inverse_length (blocks : List GgfWordTable) :
    (ggfSourceInverse blocks).length = max 1 blocks.length := by
  rw [ggfSourceInverse, ggf_source_inverse_prefix_length]
  omega

theorem ggf_source_inverse_prefix_succ_earlier (blocks : List GgfWordTable) (n row : Nat) (earlier : row ≤ n) :
    (ggfSourceInversePrefix blocks (n + 1)).getD row [] = (ggfSourceInversePrefix blocks n).getD row [] := by
  have bounded : row < (ggfSourceInversePrefix blocks n).length := by
    rw [ggf_source_inverse_prefix_length]
    omega
  rw [ggfSourceInversePrefix]
  rw [← List.getElem_eq_getD (h := by rw [List.length_append]; omega),
    ← List.getElem_eq_getD (h := bounded)]
  exact List.getElem_append_left bounded

theorem ggf_source_inverse_prefix_extension_getter (blocks : List GgfWordTable) (n added row : Nat)
    (earlier : row ≤ n) :
    (ggfSourceInversePrefix blocks (n + added)).getD row [] = (ggfSourceInversePrefix blocks n).getD row [] := by
  induction added with
  | zero => rfl
  | succ added ih =>
    rw [Nat.add_succ, ggf_source_inverse_prefix_succ_earlier blocks (n + added) row (by omega), ih]

theorem ggf_source_inverse_prefix_earlier_getter (blocks : List GgfWordTable) (n later row : Nat)
    (longEnough : n ≤ later) (earlier : row ≤ n) :
    (ggfSourceInversePrefix blocks later).getD row [] = (ggfSourceInversePrefix blocks n).getD row [] := by
  have stable := ggf_source_inverse_prefix_extension_getter blocks n (later - n) row earlier
  rw [Nat.add_sub_of_le longEnough] at stable
  exact stable

theorem ggf_source_inverse_prefix_new_row (blocks : List GgfWordTable) (n : Nat) :
    (ggfSourceInversePrefix blocks (n + 1)).getD (n + 1) [] =
      ggfSourceInverseLevel blocks (ggfSourceInversePrefix blocks n) (n + 1) := by
  rw [ggfSourceInversePrefix]
  change (((ggfSourceInversePrefix blocks n ++
    [ggfSourceInverseLevel blocks (ggfSourceInversePrefix blocks n) (n + 1)])[n + 1]?).getD []) = _
  rw [List.getElem?_append_right (by rw [ggf_source_inverse_prefix_length]; exact Nat.le_refl _),
    ggf_source_inverse_prefix_length, Nat.sub_self]
  rfl

theorem ggf_source_inverse_zero_row (blocks : List GgfWordTable) :
    (ggfSourceInverse blocks).getD 0 [] = [([], 1)] := by
  exact ggf_source_inverse_prefix_earlier_getter blocks 0 (blocks.length - 1) 0 (Nat.zero_le _) (Nat.zero_le _)

theorem ggf_source_inverse_succ_row (blocks : List GgfWordTable) (n : Nat)
    (bounded : n + 1 < (ggfSourceInverse blocks).length) :
    (ggfSourceInverse blocks).getD (n + 1) [] =
      ggfSourceInverseLevel blocks (ggfSourceInversePrefix blocks n) (n + 1) := by
  have bound : n + 1 ≤ blocks.length - 1 := by rw [ggf_source_inverse_length] at bounded; omega
  have stable := ggf_source_inverse_prefix_earlier_getter blocks (n + 1) (blocks.length - 1) (n + 1) bound (Nat.le_refl _)
  exact stable.trans (ggf_source_inverse_prefix_new_row blocks n)

theorem ggf_source_inverse_complete_native_selector (blocks : List GgfWordTable) (n : Nat)
    (bounded : n + 1 < (ggfSourceInverse blocks).length) (key : List Nat) :
    ggfDictionaryLookup ((ggfSourceInverse blocks).getD (n + 1) []) key =
      ggfSourceInverseCoefficient blocks (ggfSourceInversePrefix blocks n) (n + 1) key := by
  rw [ggf_source_inverse_succ_row blocks n bounded, ggf_source_inverse_complete_coefficient]

theorem ggf_source_inverse_output_unique (blocks : List GgfWordTable) (row : Nat)
    (bounded : row < (ggfSourceInverse blocks).length) :
    (((ggfSourceInverse blocks).getD row []).map Prod.fst).Nodup := by
  cases row with
  | zero => rw [ggf_source_inverse_zero_row]; simp
  | succ n => rw [ggf_source_inverse_succ_row blocks n bounded]; exact ggf_source_inverse_level_unique _ _ _

theorem ggf_source_inverse_whole_cached_recurrence (blocks : List GgfWordTable) (n : Nat)
    (bounded : n + 1 < (ggfSourceInverse blocks).length) :
    (ggfSourceInverse blocks).getD (n + 1) [] =
      ggfSourceInverseLevel blocks (ggfSourceInverse blocks) (n + 1) := by
  rw [ggf_source_inverse_succ_row blocks n bounded]
  apply ggf_source_inverse_level_earlier_dependencies
  intro row earlier
  have enough : n ≤ blocks.length - 1 := by rw [ggf_source_inverse_length] at bounded; omega
  exact (ggf_source_inverse_prefix_earlier_getter blocks n (blocks.length - 1) row enough (by omega)).symm


theorem ggf_source_inverse_effective_read_bounds (blocks : List GgfWordTable) (n : Nat)
    (bounded : n + 1 < (ggfSourceInverse blocks).length) (index : Fin (n + 1)) :
    index.val + 1 < blocks.length ∧
      n + 1 - (index.val + 1) < (ggfSourceInversePrefix blocks n).length := by
  rw [ggf_source_inverse_length] at bounded
  rw [ggf_source_inverse_prefix_length]
  have indexBound := index.isLt
  omega

end ReducibleFlow.Formal

