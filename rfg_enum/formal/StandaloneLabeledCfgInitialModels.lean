module
public import StandaloneLabeledCfgCellCoverage

@[expose] public section

/-! The program's exact bootstrap and every omitted in-domain lookup.
Missing proper-support cells really have count zero; the three nonzero empty
assemblies and singleton W are retained literally. -/
namespace ReducibleFlow.Formal

theorem standalone_cfg_initial_unwritten (bound : Nat) (address : LabeledTableAddress)
    (within : StandaloneCfgWithin bound address)
    (missing : address ∉ standaloneCfgCoreCells bound ++ standaloneCfgOutputCells bound) :
    standaloneCfgInitial address = labeledTableValue address := by
  simp only [List.mem_append, standalone_cfg_core_cells_member,
    standalone_cfg_output_cells_member, not_or] at missing
  cases address with
  | binomial n k => exact False.elim within
  | dyadic n => exact False.elim within
  | marked vu vm k => exact False.elim within
  | strong v =>
    change v ≤ bound at within
    change (¬ (2 ≤ v ∧ v ≤ bound)) ∧ ¬ False at missing
    cases v with
    | zero => rfl
    | succ v =>
      cases v with
      | zero => simp [standaloneCfgInitial, labeledTableValue, strong_root_number_one]
      | succ v => omega
  | blocks v k =>
    change v ≤ bound ∧ k ≤ bound at within
    change (¬ (0 < v ∧ v ≤ bound ∧ 0 < k ∧ k ≤ v)) ∧ ¬ False at missing
    by_cases zero : k = 0
    · subst k
      cases v with
      | zero =>
        change (1 : Int) = (RegionBlockNumber 0 0 : Int)
        rw [region_block_number_empty]
        rfl
      | succ v =>
        change (0 : Int) = (RegionBlockNumber (v + 1) 0 : Int)
        rw [region_block_number_nonempty_zero]
        rfl
    · have above : v < k := by omega
      have initial : standaloneCfgInitial (.blocks v k) = 0 := by
        cases v <;> cases k <;> first | rfl | omega
      rw [initial]
      change (0 : Int) = (RegionBlockNumber v k : Int)
      rw [region_block_number_above_size v k above]
      rfl
  | acyclic v k =>
    change v ≤ bound ∧ k ≤ bound at within
    change (¬ (0 < v ∧ v ≤ bound ∧ 0 < k ∧ k ≤ v)) ∧ ¬ False at missing
    by_cases zero : k = 0
    · subst k
      cases v with
      | zero => exact (region_acyclic_assembly_zero_column 0).symm
      | succ v => exact (region_acyclic_assembly_zero_column (v + 1)).symm
    · have above : v < k := by omega
      have initial : standaloneCfgInitial (.acyclic v k) = 0 := by
        cases v <;> cases k <;> first | rfl | omega
      rw [initial]
      change (0 : Int) = (RegionAcyclicAssemblyNumber v k : Int)
      rw [region_acyclic_assembly_number_above_size v k above]
      rfl
  | markedReachable a vu vm k =>
    change a = 1 ∧ vu + vm < bound ∧ k ≤ bound at within
    have one := within.1
    subst a
    change (¬ (1 = 1 ∧ 0 < vu + vm ∧ vu + vm < bound ∧ k ≤ vu + vm)) ∧ ¬ False at missing
    by_cases empty : vu + vm = 0
    · have vuZero : vu = 0 := by omega
      have vmZero : vm = 0 := by omega
      subst vu
      subst vm
      by_cases zero : k = 0
      · subst k
        exact (marked_reachable_assembly_number_zero_column 1 0 0).symm
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero
        change (0 : Int) = MarkedReachableAssemblyNumber 1 0 0 (j + 1)
        rw [marked_reachable_assembly_number_above_size 1 0 0 (j + 1) (by omega)]
    · have above : vu + vm < k := by omega
      have initial : standaloneCfgInitial (.markedReachable 1 vu vm k) = 0 := by
        cases vu <;> cases vm <;> cases k <;> first | rfl | omega
      rw [initial]
      change (0 : Int) = MarkedReachableAssemblyNumber 1 vu vm k
      rw [marked_reachable_assembly_number_above_size 1 vu vm k above]
  | reachable capacity vu k =>
    change 0 < capacity ∧ vu + capacity ≤ bound ∧ k ≤ bound at within
    change (¬ False) ∧ ¬ (0 < capacity ∧ vu + capacity ≤ bound ∧ k ≤ vu) at missing
    have above : vu < k := by omega
    change (0 : Int) = (RegionReachablePoolAssemblyNumber capacity vu k : Int)
    rw [region_reachable_pool_number_above_size capacity vu k above]
    rfl
  | source n =>
    change n ≤ bound at within
    change (¬ False) ∧ ¬ (0 < n ∧ n ≤ bound) at missing
    have zero : n = 0 := by omega
    subst n
    rfl
  | rooted n =>
    change n ≤ bound at within
    change (¬ False) ∧ ¬ (0 < n ∧ n ≤ bound) at missing
    have zero : n = 0 := by omega
    subst n
    rfl

theorem standalone_cfg_cells_within (bound : Nat) (address : LabeledTableAddress)
    (member : address ∈ standaloneCfgCoreCells bound ++ standaloneCfgOutputCells bound) :
    StandaloneCfgWithin bound address := by
  rw [List.mem_append, standalone_cfg_core_cells_member, standalone_cfg_output_cells_member] at member
  exact standalone_cfg_written_within bound address member

theorem standalone_cfg_cells_expression_model (bound : Nat) (address : LabeledTableAddress)
    (member : address ∈ standaloneCfgCoreCells bound ++ standaloneCfgOutputCells bound) :
    (standaloneCfgExpression address).eval labeledTableValue = labeledTableValue address := by
  rw [List.mem_append, standalone_cfg_core_cells_member, standalone_cfg_output_cells_member] at member
  exact standalone_cfg_written_expression_model bound address member

end ReducibleFlow.Formal

