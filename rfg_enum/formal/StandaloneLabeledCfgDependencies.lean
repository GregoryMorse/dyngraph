module
public import StandaloneLabeledCfgCoreDependencies

@[expose] public section

/-! All lookup coordinates of the actual staged standalone program are
in its proved domain and earlier than their consuming cell. -/
namespace ReducibleFlow.Formal

theorem standalone_cfg_core_rank_before_output (bound mass stage slot : Nat)
    (bounded : mass ≤ bound) (stageBound : stage < 3) (slotBound : slot < standaloneCfgWidth bound) :
    (3 * mass + stage) * standaloneCfgWidth bound + slot < 3 * (bound + 1) * standaloneCfgWidth bound := by
  have before := bounded_rank_slot_before (standaloneCfgWidth bound) (3 * mass + stage)
    (3 * (bound + 1)) slot 0 slotBound (by omega)
  simpa only [Nat.add_zero] using before

theorem standalone_cfg_reachable_dependencies (bound capacity vu blocks : Nat)
    (positive : 0 < capacity) (total : vu + capacity ≤ bound) (blockBound : blocks ≤ bound)
    (child : LabeledTableAddress)
    (reference : child ∈ (standaloneCfgReachableExpression vu capacity blocks).references) :
    StandaloneCfgBelow bound (.reachable capacity vu blocks) child := by
  by_cases empty : vu = 0
  · simp [standaloneCfgReachableExpression, empty, CachedIntExpr.references] at reference
  · by_cases zero : blocks = 0
    · simp [standaloneCfgReachableExpression, empty, zero, CachedIntExpr.references] at reference
    · rw [standaloneCfgReachableExpression, ite_eq_right empty, ite_eq_right zero] at reference
      simp only [CachedIntExpr.references, List.mem_append, List.not_mem_nil, or_false, List.mem_singleton] at reference
      rcases reference with main | correction
      · subst child
        constructor
        · change vu ≤ bound ∧ blocks ≤ bound
          omega
        · have core := standalone_cfg_core_rank_before_output bound vu 2 (2 * blocks + 1) (by omega)
            (by omega) (standalone_cfg_block_slot_bound bound blocks blockBound)
          simp only [standaloneCfgRank]
          omega
      · rw [cached_prefix_sum_reference] at correction
        obtain ⟨keptBlocks, fewerBlocks, correction⟩ := correction
        rw [cached_prefix_sum_reference] at correction
        obtain ⟨keptVertices, fewerVertices, correction⟩ := correction
        simp only [CachedIntExpr.references, List.mem_append, List.not_mem_nil, false_or, or_false,
          List.mem_singleton] at correction
        rcases correction with kept | rest <;> subst child
        · constructor
          · change 0 < capacity ∧ keptVertices + capacity ≤ bound ∧ keptBlocks ≤ bound
            omega
          · have before := standalone_cfg_cycle_rank_before bound (keptVertices + capacity) 0
                (capacity * (bound + 1) + keptBlocks) (vu + capacity) 0 (capacity * (bound + 1) + blocks)
                (by omega) (standalone_cfg_pair_slot_bound bound capacity keptBlocks (by omega) (by omega)) (by omega)
            simp only [standaloneCfgRank, Nat.add_zero] at *
            omega
        · constructor
          · change vu - keptVertices ≤ bound ∧ blocks - keptBlocks ≤ bound
            omega
          · have core := standalone_cfg_core_rank_before_output bound (vu - keptVertices) 2
                (2 * (blocks - keptBlocks) + 1) (by omega) (by omega)
                (standalone_cfg_block_slot_bound bound (blocks - keptBlocks) (by omega))
            simp only [standaloneCfgRank]
            omega

theorem standalone_cfg_source_dependencies (bound n : Nat) (positive : 0 < n) (bounded : n ≤ bound)
    (child : LabeledTableAddress) (reference : child ∈ (standaloneCfgSourceExpression n).references) :
    StandaloneCfgBelow bound (.source n) child := by
  by_cases one : n = 1
  · simp [standaloneCfgSourceExpression, one, CachedIntExpr.references] at reference
  · rw [standaloneCfgSourceExpression, ite_eq_right one, cached_prefix_sum_reference] at reference
    obtain ⟨blocks, blockBound, reference⟩ := reference
    simp only [CachedIntExpr.references, List.mem_singleton] at reference
    subst child
    have total : n - 1 + 1 = n := by omega
    constructor
    · change 0 < 1 ∧ n - 1 + 1 ≤ bound ∧ blocks ≤ bound
      omega
    · have before := standalone_cfg_cycle_rank_before bound n 0 (1 * (bound + 1) + blocks) n 1 0
          (by omega) (standalone_cfg_pair_slot_bound bound 1 blocks (by omega) (by omega)) (Or.inr (Or.inl ⟨rfl, by omega⟩))
      simp only [standaloneCfgRank]
      rw [total]
      simp only [Nat.add_zero] at before
      omega

theorem standalone_cfg_rooted_dependencies (bound n : Nat) (_positive : 0 < n) (bounded : n ≤ bound)
    (child : LabeledTableAddress) (reference : child ∈ (standaloneCfgRootedExpression n).references) :
    StandaloneCfgBelow bound (.rooted n) child := by
  rw [standaloneCfgRootedExpression, cached_prefix_sum_reference] at reference
  obtain ⟨i, regionBound, reference⟩ := reference
  simp only [CachedIntExpr.references, List.mem_append, List.not_mem_nil, false_or, List.mem_singleton] at reference
  rcases reference with strong | rest
  · subst child
    constructor
    · change i + 1 ≤ bound
      omega
    · have core := standalone_cfg_core_rank_before_output bound (i + 1) 1 0 (by omega) (by omega)
          (standalone_cfg_width_positive bound)
      simp only [standaloneCfgRank, Nat.add_zero] at *
      omega
  · rw [cached_prefix_sum_reference] at rest
    obtain ⟨blocks, blockBound, rest⟩ := rest
    simp only [CachedIntExpr.references, List.mem_singleton] at rest
    subst child
    have total : n - (i + 1) + (i + 1) = n := by omega
    constructor
    · change 0 < i + 1 ∧ n - (i + 1) + (i + 1) ≤ bound ∧ blocks ≤ bound
      omega
    · have before := standalone_cfg_cycle_rank_before bound n 0 ((i + 1) * (bound + 1) + blocks) n 2 0
          (by omega) (standalone_cfg_pair_slot_bound bound (i + 1) blocks (by omega) (by omega))
          (Or.inr (Or.inl ⟨rfl, by omega⟩))
      simp only [standaloneCfgRank]
      rw [total]
      simp only [Nat.add_zero] at before
      omega

theorem standalone_cfg_actual_dependencies (bound : Nat) (parent : LabeledTableAddress)
    (member : parent ∈ standaloneCfgCoreCells bound ++ standaloneCfgOutputCells bound)
    (child : LabeledTableAddress) (reference : child ∈ (standaloneCfgExpression parent).references) :
    StandaloneCfgBelow bound parent child := by
  rw [List.mem_append, standalone_cfg_core_cells_member, standalone_cfg_output_cells_member] at member
  cases parent <;> simp only [StandaloneCfgCoreWritten, StandaloneCfgOutputWritten, false_or, or_false] at member
  all_goals try omega
  case strong v => exact standalone_cfg_strong_dependencies bound v member.1 member.2 child reference
  case blocks v k => exact standalone_cfg_block_dependencies bound v k member.2.2.1 member.2.2.2 member.2.1 child reference
  case acyclic v k => exact standalone_cfg_acyclic_dependencies bound v k member.2.2.1 member.2.2.2 member.2.1 child reference
  case reachable capacity vu k =>
    exact standalone_cfg_reachable_dependencies bound capacity vu k member.1 member.2.1
      (by omega) child reference
  case markedReachable a vu vm k =>
    have one := member.1
    subst a
    exact standalone_cfg_marked_reachable_dependencies bound vu vm k member.2.2.1 (by omega) child reference
  case source n => exact standalone_cfg_source_dependencies bound n member.1 member.2 child reference
  case rooted n => exact standalone_cfg_rooted_dependencies bound n member.1 member.2 child reference

end ReducibleFlow.Formal

