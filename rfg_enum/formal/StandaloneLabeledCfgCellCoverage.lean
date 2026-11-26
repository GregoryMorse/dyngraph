module
public import StandaloneLabeledCfgOperatorModels

@[expose] public section

/-! Exact written-cell supports of the public program's two staged loops.
These are the actual triangular loops; no sorted replacement schedule is used. -/
namespace ReducibleFlow.Formal

def StandaloneCfgCoreWritten (bound : Nat) : LabeledTableAddress → Prop
  | .strong v => 2 ≤ v ∧ v ≤ bound
  | .blocks v k => 0 < v ∧ v ≤ bound ∧ 0 < k ∧ k ≤ v
  | .acyclic v k => 0 < v ∧ v ≤ bound ∧ 0 < k ∧ k ≤ v
  | .markedReachable a vu vm k => a = 1 ∧ 0 < vu + vm ∧ vu + vm < bound ∧ k ≤ vu + vm
  | _ => False

def StandaloneCfgOutputWritten (bound : Nat) : LabeledTableAddress → Prop
  | .reachable capacity vu k => 0 < capacity ∧ vu + capacity ≤ bound ∧ k ≤ vu
  | .source n => 0 < n ∧ n ≤ bound
  | .rooted n => 0 < n ∧ n ≤ bound
  | _ => False

def StandaloneCfgWithin (bound : Nat) : LabeledTableAddress → Prop
  | .strong v => v ≤ bound
  | .blocks v k => v ≤ bound ∧ k ≤ bound
  | .acyclic v k => v ≤ bound ∧ k ≤ bound
  | .markedReachable a vu vm k => a = 1 ∧ vu + vm < bound ∧ k ≤ bound
  | .reachable capacity vu k => 0 < capacity ∧ vu + capacity ≤ bound ∧ k ≤ bound
  | .source n => n ≤ bound
  | .rooted n => n ≤ bound
  | _ => False

theorem standalone_cfg_core_cells_member (bound : Nat) (address : LabeledTableAddress) :
    address ∈ standaloneCfgCoreCells bound ↔ StandaloneCfgCoreWritten bound address := by
  cases address with
  | binomial n k => simp [standaloneCfgCoreCells, standaloneCfgCoreRow, StandaloneCfgCoreWritten]
  | dyadic n => simp [standaloneCfgCoreCells, standaloneCfgCoreRow, StandaloneCfgCoreWritten]
  | reachable a n k => simp [standaloneCfgCoreCells, standaloneCfgCoreRow, StandaloneCfgCoreWritten]
  | marked vu vm k => simp [standaloneCfgCoreCells, standaloneCfgCoreRow, StandaloneCfgCoreWritten]
  | source n => simp [standaloneCfgCoreCells, standaloneCfgCoreRow, StandaloneCfgCoreWritten]
  | rooted n => simp [standaloneCfgCoreCells, standaloneCfgCoreRow, StandaloneCfgCoreWritten]
  | strong v =>
    simp only [standaloneCfgCoreCells, List.mem_flatMap, List.mem_range, StandaloneCfgCoreWritten]
    constructor
    · rintro ⟨i, outer, inner⟩
      by_cases small : i + 1 < 2
      · simp [standaloneCfgCoreRow, small] at inner
      · simp [standaloneCfgCoreRow, small] at inner
        omega
    · rintro ⟨nontrivial, bounded⟩
      refine ⟨v - 1, by omega, ?_⟩
      have same : v - 1 + 1 = v := by omega
      simp [standaloneCfgCoreRow, same, show ¬ v < 2 from by omega]
  | blocks v k =>
    simp only [standaloneCfgCoreCells, List.mem_flatMap, List.mem_range, StandaloneCfgCoreWritten]
    constructor
    · rintro ⟨i, outer, inner⟩
      by_cases small : i + 1 < 2 <;> simp [standaloneCfgCoreRow, small] at inner
      all_goals obtain ⟨j, lower, same, key⟩ := inner; omega
    · rintro ⟨positive, bounded, keyPositive, keyBound⟩
      refine ⟨v - 1, by omega, ?_⟩
      have same : v - 1 + 1 = v := by omega
      have key : k - 1 + 1 = k := by omega
      simp only [standaloneCfgCoreRow, same, List.mem_append]
      apply Or.inr
      exact List.mem_flatMap.mpr ⟨k - 1, List.mem_range.mpr (by omega), by simp [key]⟩
  | acyclic v k =>
    simp only [standaloneCfgCoreCells, List.mem_flatMap, List.mem_range, StandaloneCfgCoreWritten]
    constructor
    · rintro ⟨i, outer, inner⟩
      by_cases small : i + 1 < 2 <;> simp [standaloneCfgCoreRow, small] at inner
      all_goals obtain ⟨j, lower, same, key⟩ := inner; omega
    · rintro ⟨positive, bounded, keyPositive, keyBound⟩
      refine ⟨v - 1, by omega, ?_⟩
      have same : v - 1 + 1 = v := by omega
      have key : k - 1 + 1 = k := by omega
      simp only [standaloneCfgCoreRow, same, List.mem_append]
      apply Or.inr
      exact List.mem_flatMap.mpr ⟨k - 1, List.mem_range.mpr (by omega), by simp [key]⟩
  | markedReachable a vu vm k =>
    simp only [standaloneCfgCoreCells, List.mem_flatMap, List.mem_range, StandaloneCfgCoreWritten]
    constructor
    · rintro ⟨i, outer, inner⟩
      by_cases small : i + 1 < 2
      · simp [standaloneCfgCoreRow, small] at inner
      · simp [standaloneCfgCoreRow, small] at inner
        obtain ⟨marked, markedBound, blocks, blockBound, one, unmarked, sameMarked, sameBlocks⟩ := inner
        omega
    · rintro ⟨one, positive, bounded, keyBound⟩
      subst a
      refine ⟨vu + vm, bounded, ?_⟩
      simp only [standaloneCfgCoreRow, ite_eq_right (show ¬ vu + vm + 1 < 2 from by omega),
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      apply Or.inl
      apply Or.inl
      apply List.mem_flatMap.mpr
      refine ⟨vm, List.mem_range.mpr (by omega), ?_⟩
      apply List.mem_map.mpr
      refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
      congr 1
      omega

theorem standalone_cfg_output_cells_member (bound : Nat) (address : LabeledTableAddress) :
    address ∈ standaloneCfgOutputCells bound ↔ StandaloneCfgOutputWritten bound address := by
  cases address with
  | binomial n k => simp [standaloneCfgOutputCells, standaloneCfgOutputRow, StandaloneCfgOutputWritten]
  | dyadic n => simp [standaloneCfgOutputCells, standaloneCfgOutputRow, StandaloneCfgOutputWritten]
  | strong n => simp [standaloneCfgOutputCells, standaloneCfgOutputRow, StandaloneCfgOutputWritten]
  | blocks n k => simp [standaloneCfgOutputCells, standaloneCfgOutputRow, StandaloneCfgOutputWritten]
  | acyclic n k => simp [standaloneCfgOutputCells, standaloneCfgOutputRow, StandaloneCfgOutputWritten]
  | marked vu vm k => simp [standaloneCfgOutputCells, standaloneCfgOutputRow, StandaloneCfgOutputWritten]
  | markedReachable a vu vm k => simp [standaloneCfgOutputCells, standaloneCfgOutputRow, StandaloneCfgOutputWritten]
  | source n =>
    simp [standaloneCfgOutputCells, standaloneCfgOutputRow, StandaloneCfgOutputWritten]
    constructor
    · rintro ⟨i, bounded, same⟩
      omega
    · rintro ⟨positive, bounded⟩
      exact ⟨n - 1, by omega, by omega⟩
  | rooted n =>
    simp [standaloneCfgOutputCells, standaloneCfgOutputRow, StandaloneCfgOutputWritten]
    constructor
    · rintro ⟨i, bounded, same⟩
      omega
    · rintro ⟨positive, bounded⟩
      exact ⟨n - 1, by omega, by omega⟩
  | reachable a vu k =>
    simp only [standaloneCfgOutputCells, List.mem_flatMap, List.mem_range, StandaloneCfgOutputWritten]
    constructor
    · rintro ⟨i, outer, inner⟩
      simp [standaloneCfgOutputRow] at inner
      obtain ⟨j, capacityBound, blocks, blockBound, capacity, vertices, key⟩ := inner
      omega
    · rintro ⟨positive, bounded, keyBound⟩
      refine ⟨vu + a - 1, by omega, ?_⟩
      have total : vu + a - 1 + 1 = vu + a := by omega
      simp only [standaloneCfgOutputRow, total, List.mem_append]
      apply Or.inl
      apply List.mem_flatMap.mpr
      refine ⟨a - 1, List.mem_range.mpr (by omega), ?_⟩
      apply List.mem_map.mpr
      refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
      congr 1 <;> omega

theorem standalone_cfg_written_within (bound : Nat) (address : LabeledTableAddress)
    (written : StandaloneCfgCoreWritten bound address ∨ StandaloneCfgOutputWritten bound address) :
    StandaloneCfgWithin bound address := by
  cases address <;> simp only [StandaloneCfgCoreWritten, StandaloneCfgOutputWritten, StandaloneCfgWithin, false_or, or_false] at * <;> omega

theorem standalone_cfg_written_expression_model (bound : Nat) (address : LabeledTableAddress)
    (written : StandaloneCfgCoreWritten bound address ∨ StandaloneCfgOutputWritten bound address) :
    (standaloneCfgExpression address).eval labeledTableValue = labeledTableValue address := by
  cases address <;> simp only [StandaloneCfgCoreWritten, StandaloneCfgOutputWritten, false_or, or_false] at written
  all_goals try omega
  case strong v => exact standalone_cfg_strong_expression_model v (by omega)
  case blocks v k =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact standalone_cfg_block_expression_model n j (by omega)
  case acyclic v k => exact standalone_cfg_acyclic_expression_model v k (by omega) (by omega)
  case reachable capacity vu k => exact standalone_cfg_reachable_expression_model vu capacity k
  case markedReachable a vu vm k =>
    have one : a = 1 := by omega
    subst a
    exact standalone_cfg_marked_reachable_expression_model vu vm k
  case source n => exact standalone_cfg_source_expression_model n (by omega)
  case rooted n => exact standalone_cfg_rooted_expression_model n (by omega)

end ReducibleFlow.Formal

