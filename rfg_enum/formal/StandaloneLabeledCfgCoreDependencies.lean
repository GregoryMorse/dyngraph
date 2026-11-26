module
public import StandaloneLabeledCfgScheduleOrder

@[expose] public section

/-! Proper and zero-default dependencies of the literal standalone core. -/
namespace ReducibleFlow.Formal

def StandaloneCfgBelow (bound : Nat) (parent child : LabeledTableAddress) : Prop :=
  StandaloneCfgWithin bound child ∧ standaloneCfgRank bound child < standaloneCfgRank bound parent

theorem standalone_cfg_cycle_rank_before (bound first firstStage firstSlot second secondStage secondSlot : Nat)
    (stage : firstStage < 3) (slot : firstSlot < standaloneCfgWidth bound)
    (earlier : first < second ∨ (first = second ∧ firstStage < secondStage) ∨
      (first = second ∧ firstStage = secondStage ∧ firstSlot < secondSlot)) :
    (3 * first + firstStage) * standaloneCfgWidth bound + firstSlot <
      (3 * second + secondStage) * standaloneCfgWidth bound + secondSlot := by
  rcases earlier with mass | ⟨same, nextStage⟩ | ⟨same, sameStage, nextSlot⟩
  · exact bounded_rank_slot_before (standaloneCfgWidth bound) _ _ _ _ slot (by omega)
  · exact bounded_rank_slot_before (standaloneCfgWidth bound) _ _ _ _ slot (by omega)
  · subst second
    subst secondStage
    omega

theorem standalone_cfg_block_dependencies (bound v k : Nat) (positive : 0 < k) (supported : k ≤ v)
    (bounded : v ≤ bound) (child : LabeledTableAddress)
    (reference : child ∈ (standaloneCfgBlockExpression v k).references) :
    StandaloneCfgBelow bound (.blocks v k) child := by
  rw [standaloneCfgBlockExpression, cached_prefix_sum_reference] at reference
  obtain ⟨i, smaller, reference⟩ := reference
  simp only [CachedIntExpr.references, List.mem_append, List.not_mem_nil, false_or,
    List.mem_singleton] at reference
  rcases reference with content | back
  · by_cases one : i + 1 = 1
    · simp [standaloneCfgContent, one, CachedIntExpr.references] at content
    · simp only [standaloneCfgContent, ite_eq_right one, CachedIntExpr.references, List.mem_append,
        List.not_mem_nil, false_or, List.mem_singleton] at content
      subst child
      constructor
      · change i + 1 ≤ bound
        omega
      · change (3 * (i + 1) + 1) * standaloneCfgWidth bound + 0 <
          (3 * v + 2) * standaloneCfgWidth bound + 2 * k
        exact standalone_cfg_cycle_rank_before _ _ _ _ _ _ _ (by omega)
          (standalone_cfg_width_positive bound) (by omega)
  · subst child
    constructor
    · change v - (i + 1) ≤ bound ∧ k - 1 ≤ bound
      omega
    · exact standalone_cfg_cycle_rank_before bound (v - (i + 1)) 2 (2 * (k - 1)) v 2 (2 * k)
        (by omega) (by have slot := standalone_cfg_block_slot_bound bound (k - 1) (by omega); omega) (by omega)

theorem standalone_cfg_acyclic_dependencies (bound v k : Nat) (_positive : 0 < k) (supported : k ≤ v)
    (bounded : v ≤ bound) (child : LabeledTableAddress)
    (reference : child ∈ (standaloneCfgAcyclicExpression v k).references) :
    StandaloneCfgBelow bound (.acyclic v k) child := by
  rw [standaloneCfgAcyclicExpression, cached_prefix_sum_reference] at reference
  obtain ⟨j, selected, reference⟩ := reference
  rw [cached_prefix_sum_reference] at reference
  obtain ⟨i, smaller, reference⟩ := reference
  simp only [CachedIntExpr.references, List.mem_append, List.not_mem_nil, false_or, or_false,
    List.mem_singleton] at reference
  rcases reference with same | same <;> subst child
  · constructor
    · change j + 1 + i ≤ bound ∧ j + 1 ≤ bound
      omega
    · change (3 * (j + 1 + i) + 2) * standaloneCfgWidth bound + 2 * (j + 1) <
        (3 * v + 2) * standaloneCfgWidth bound + (2 * k + 1)
      exact standalone_cfg_cycle_rank_before _ _ _ _ _ _ _ (by omega)
        (by have slot := standalone_cfg_block_slot_bound bound (j + 1) (by omega); omega) (by omega)
  · constructor
    · change v - (j + 1 + i) ≤ bound ∧ k - (j + 1) ≤ bound
      omega
    · change (3 * (v - (j + 1 + i)) + 2) * standaloneCfgWidth bound + (2 * (k - (j + 1)) + 1) <
        (3 * v + 2) * standaloneCfgWidth bound + (2 * k + 1)
      exact standalone_cfg_cycle_rank_before _ _ _ _ _ _ _ (by omega)
        (standalone_cfg_block_slot_bound bound (k - (j + 1)) (by omega)) (by omega)

theorem standalone_cfg_marked_dependencies (bound vu vm blocks parentMass : Nat)
    (total : vu + vm < parentMass) (parentBound : parentMass ≤ bound) (blockBound : blocks ≤ bound)
    (parentStage parentSlot : Nat) (child : LabeledTableAddress)
    (reference : child ∈ (standaloneCfgMarkedExpression vu vm blocks).references) :
    StandaloneCfgWithin bound child ∧ standaloneCfgRank bound child <
      (3 * parentMass + parentStage) * standaloneCfgWidth bound + parentSlot := by
  rw [standaloneCfgMarkedExpression, cached_prefix_sum_reference] at reference
  obtain ⟨ku, splitBound, reference⟩ := reference
  simp only [CachedIntExpr.references, List.mem_append, List.not_mem_nil, false_or, or_false,
    List.mem_singleton] at reference
  rcases reference with same | same <;> subst child
  · constructor
    · change vu ≤ bound ∧ ku ≤ bound
      omega
    · change (3 * vu + 2) * standaloneCfgWidth bound + (2 * ku + 1) < _
      exact standalone_cfg_cycle_rank_before _ _ _ _ _ _ _ (by omega)
        (standalone_cfg_block_slot_bound bound ku (by omega)) (by omega)
  · constructor
    · change vm ≤ bound ∧ blocks - ku ≤ bound
      omega
    · exact standalone_cfg_cycle_rank_before bound vm 2 (2 * (blocks - ku)) parentMass parentStage parentSlot
        (by omega) (by have slot := standalone_cfg_block_slot_bound bound (blocks - ku) (by omega); omega) (by omega)

theorem standalone_cfg_marked_reachable_dependencies (bound vu vm blocks : Nat)
    (total : vu + vm < bound) (blockBound : blocks ≤ bound) (child : LabeledTableAddress)
    (reference : child ∈ (standaloneCfgMarkedReachableExpression vu vm blocks).references) :
    StandaloneCfgBelow bound (.markedReachable 1 vu vm blocks) child := by
  by_cases zero : blocks = 0
  · simp [standaloneCfgMarkedReachableExpression, zero, CachedIntExpr.references] at reference
  · rw [standaloneCfgMarkedReachableExpression, ite_eq_right zero] at reference
    simp only [CachedIntExpr.references, List.mem_append, List.not_mem_nil, or_false] at reference
    rcases reference with product | correction
    · have below := standalone_cfg_marked_dependencies bound vu vm blocks (vu + vm + 1)
        (by omega) (by omega) blockBound 0 (vm * (bound + 1) + blocks) child product
      simpa only [StandaloneCfgBelow, standaloneCfgRank, Nat.add_zero, Nat.add_assoc] using below
    · rw [cached_prefix_sum_reference] at correction
      obtain ⟨keptBlocks, fewerBlocks, correction⟩ := correction
      rw [cached_prefix_sum_reference] at correction
      obtain ⟨keptUnmarked, fewerUnmarked, correction⟩ := correction
      rw [cached_prefix_sum_reference] at correction
      obtain ⟨keptMarked, fewerMarked, correction⟩ := correction
      simp only [CachedIntExpr.references, List.mem_append, List.not_mem_nil, false_or, or_false,
        List.mem_singleton] at correction
      rcases correction with kept | rest
      · subst child
        constructor
        · change 1 = 1 ∧ keptUnmarked + keptMarked < bound ∧ keptBlocks ≤ bound
          omega
        · simp only [standaloneCfgRank, Nat.add_assoc]
          change (3 * (keptUnmarked + keptMarked + 1) + 0) * standaloneCfgWidth bound +
            (keptMarked * (bound + 1) + keptBlocks) <
            (3 * (vu + vm + 1) + 0) * standaloneCfgWidth bound + (vm * (bound + 1) + blocks)
          apply standalone_cfg_cycle_rank_before
          · omega
          · exact standalone_cfg_pair_slot_bound bound keptMarked keptBlocks (by omega) (by omega)
          · by_cases smaller : keptUnmarked + keptMarked < vu + vm
            · exact Or.inl (by omega)
            · have sameUnmarked : keptUnmarked = vu := by omega
              have sameMarked : keptMarked = vm := by omega
              subst keptUnmarked
              subst keptMarked
              exact Or.inr (Or.inr ⟨rfl, rfl, by omega⟩)
      · have below := standalone_cfg_marked_dependencies bound (vu - keptUnmarked) (vm - keptMarked)
          (blocks - keptBlocks) (vu + vm + 1) (by omega) (by omega) (by omega)
          0 (vm * (bound + 1) + blocks) child rest
        simpa only [StandaloneCfgBelow, standaloneCfgRank, Nat.add_zero, Nat.add_assoc] using below

theorem standalone_cfg_strong_dependencies (bound v : Nat) (_nontrivial : 2 ≤ v) (bounded : v ≤ bound)
    (child : LabeledTableAddress) (reference : child ∈ (standaloneCfgStrongExpression v).references) :
    StandaloneCfgBelow bound (.strong v) child := by
  rw [standaloneCfgStrongExpression, cached_prefix_sum_reference] at reference
  obtain ⟨marked, markedBound, reference⟩ := reference
  simp only [CachedIntExpr.references, List.mem_append, List.not_mem_nil, false_or] at reference
  rw [cached_prefix_sum_reference] at reference
  obtain ⟨blocks, blockBound, reference⟩ := reference
  simp only [CachedIntExpr.references, List.mem_singleton] at reference
  subst child
  have mass : v - 1 - marked + marked + 1 = v := by omega
  constructor
  · change 1 = 1 ∧ v - 1 - marked + marked < bound ∧ blocks ≤ bound
    omega
  · simp only [standaloneCfgRank]
    rw [mass]
    simp only [Nat.add_assoc]
    change (3 * v + 0) * standaloneCfgWidth bound + (marked * (bound + 1) + blocks) <
      (3 * v + 1) * standaloneCfgWidth bound + 0
    exact standalone_cfg_cycle_rank_before _ _ _ _ _ _ _ (by omega)
      (standalone_cfg_pair_slot_bound bound marked blocks (by omega) (by omega)) (Or.inr (Or.inl ⟨rfl, by omega⟩))

end ReducibleFlow.Formal

