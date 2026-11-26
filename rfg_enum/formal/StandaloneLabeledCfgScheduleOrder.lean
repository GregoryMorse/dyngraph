module
public import StandaloneLabeledCfgRanks

@[expose] public section

/-! Pairwise order of the literal standalone loop list. -/
namespace ReducibleFlow.Formal

theorem standalone_cfg_block_row_ordered (bound v : Nat) :
    ((List.range v).flatMap (fun i =>
      [LabeledTableAddress.blocks v (i + 1), LabeledTableAddress.acyclic v (i + 1)])).Pairwise
      (fun a b => standaloneCfgRank bound a ≤ standaloneCfgRank bound b) := by
  apply standalone_cfg_range_flatmap_order
  · intro i _
    apply List.pairwise_cons.mpr
    refine ⟨?_, by simp⟩
    intro b member
    have same : b = LabeledTableAddress.acyclic v (i + 1) := by simpa only [List.mem_singleton] using member
    subst b
    simp only [standaloneCfgRank]
    omega
  · intro i j before _ a first b second
    simp only [List.mem_cons, List.not_mem_nil, or_false] at first second
    rcases first with first | first <;> rcases second with second | second <;>
      subst a <;> subst b <;> simp only [standaloneCfgRank] <;> omega

theorem standalone_cfg_core_row_ordered (bound v : Nat) (bounded : v ≤ bound) :
    (standaloneCfgCoreRow v).Pairwise (fun a b => standaloneCfgRank bound a ≤ standaloneCfgRank bound b) := by
  by_cases small : v < 2
  · simp only [standaloneCfgCoreRow, ite_eq_left small, List.nil_append]
    exact standalone_cfg_block_row_ordered bound v
  · let marks := (List.range v).flatMap (fun m => (List.range v).map (fun k =>
      LabeledTableAddress.markedReachable 1 (v - 1 - m) m k))
    have marksSorted : marks.Pairwise (fun a b => standaloneCfgRank bound a ≤ standaloneCfgRank bound b) := by
      apply standalone_cfg_range_flatmap_order
      · intro m _
        apply standalone_cfg_range_map_order
        intro i j earlier _
        simp only [standaloneCfgRank]
        omega
      · intro m other earlier otherBound a first b second
        obtain ⟨k, kBound, same⟩ := List.mem_map.mp first
        obtain ⟨otherK, otherKBound, otherSame⟩ := List.mem_map.mp second
        subst a
        subst b
        have kSmall := List.mem_range.mp kBound
        have total : v - 1 - m + m + 1 = v := by omega
        have otherTotal : v - 1 - other + other + 1 = v := by omega
        have slots := bounded_rank_slot_before (bound + 1) m other k otherK (by omega) earlier
        simp only [standaloneCfgRank]
        rw [total, otherTotal]
        omega
    have marksBefore : ∀ a, a ∈ marks → standaloneCfgRank bound a ≤ standaloneCfgRank bound (LabeledTableAddress.strong v) := by
      intro a member
      obtain ⟨m, mBound, atRow⟩ := List.mem_flatMap.mp member
      obtain ⟨k, kBound, same⟩ := List.mem_map.mp atRow
      subst a
      have mSmall := List.mem_range.mp mBound
      have kSmall := List.mem_range.mp kBound
      have total : v - 1 - m + m + 1 = v := by omega
      have slot := standalone_cfg_pair_slot_bound bound m k (by omega) (by omega)
      simp only [standaloneCfgRank]
      rw [total]
      simp only [Nat.add_mul]
      omega
    have firstSorted : (marks ++ [LabeledTableAddress.strong v]).Pairwise
        (fun a b => standaloneCfgRank bound a ≤ standaloneCfgRank bound b) := by
      apply List.pairwise_append.mpr
      refine ⟨marksSorted, by simp, ?_⟩
      intro a first b last
      have same : b = LabeledTableAddress.strong v := by simpa only [List.mem_singleton] using last
      subst b
      exact marksBefore a first
    rw [standaloneCfgCoreRow, ite_eq_right small]
    change ((marks ++ [LabeledTableAddress.strong v]) ++ (List.range v).flatMap
      (fun i => [LabeledTableAddress.blocks v (i + 1), LabeledTableAddress.acyclic v (i + 1)])).Pairwise _
    apply List.pairwise_append.mpr
    refine ⟨firstSorted, standalone_cfg_block_row_ordered bound v, ?_⟩
    intro a first b last
    have firstBefore : standaloneCfgRank bound a ≤ standaloneCfgRank bound (LabeledTableAddress.strong v) := by
      rcases List.mem_append.mp first with atMarks | atStrong
      · exact marksBefore a atMarks
      · have same : a = LabeledTableAddress.strong v := by simpa only [List.mem_singleton] using atStrong
        subst a
        exact Nat.le_refl _
    obtain ⟨i, _, atPair⟩ := List.mem_flatMap.mp last
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atPair
    rcases atPair with same | same <;> subst b <;>
      simp only [standaloneCfgRank, Nat.add_mul] at * <;> omega

theorem standalone_cfg_output_row_ordered (bound n : Nat) (bounded : n ≤ bound) :
    (standaloneCfgOutputRow n).Pairwise (fun a b => standaloneCfgRank bound a ≤ standaloneCfgRank bound b) := by
  let rows := (List.range n).flatMap (fun i =>
    (List.range (n - (i + 1) + 1)).map (fun k => LabeledTableAddress.reachable (i + 1) (n - (i + 1)) k))
  have rowsSorted : rows.Pairwise (fun a b => standaloneCfgRank bound a ≤ standaloneCfgRank bound b) := by
    apply standalone_cfg_range_flatmap_order
    · intro i _
      apply standalone_cfg_range_map_order
      intro k otherK earlier _
      simp only [standaloneCfgRank]
      omega
    · intro i j earlier jBound a first b second
      obtain ⟨k, kBound, same⟩ := List.mem_map.mp first
      obtain ⟨otherK, _, otherSame⟩ := List.mem_map.mp second
      subst a
      subst b
      have kSmall := List.mem_range.mp kBound
      have total : n - (i + 1) + (i + 1) = n := by omega
      have otherTotal : n - (j + 1) + (j + 1) = n := by omega
      have slots := bounded_rank_slot_before (bound + 1) (i + 1) (j + 1) k otherK (by omega) (by omega)
      simp only [standaloneCfgRank]
      rw [total, otherTotal]
      omega
  change (rows ++ [LabeledTableAddress.source n, LabeledTableAddress.rooted n]).Pairwise _
  apply List.pairwise_append.mpr
  refine ⟨rowsSorted, ?_, ?_⟩
  · apply List.pairwise_cons.mpr
    refine ⟨?_, by simp⟩
    intro b member
    have same : b = LabeledTableAddress.rooted n := by simpa only [List.mem_singleton] using member
    subst b
    have width := standalone_cfg_width_positive bound
    simp only [standaloneCfgRank, Nat.add_mul]
    omega
  · intro a first b last
    obtain ⟨i, iBound, atRow⟩ := List.mem_flatMap.mp first
    obtain ⟨k, kBound, same⟩ := List.mem_map.mp atRow
    subst a
    have iSmall := List.mem_range.mp iBound
    have kSmall := List.mem_range.mp kBound
    have total : n - (i + 1) + (i + 1) = n := by omega
    have slot := standalone_cfg_pair_slot_bound bound (i + 1) k (by omega) (by omega)
    have width := standalone_cfg_width_positive bound
    simp only [Nat.add_mul] at slot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at last
    rcases last with same | same <;> subst b <;>
      simp only [standaloneCfgRank] <;> rw [total] <;>
      simp only [Nat.add_mul] <;> omega

theorem standalone_cfg_actual_schedule_ordered (bound : Nat) :
    (standaloneCfgCoreCells bound ++ standaloneCfgOutputCells bound).Pairwise
      (fun a b => standaloneCfgRank bound a ≤ standaloneCfgRank bound b) := by
  apply List.pairwise_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply standalone_cfg_range_flatmap_order
    · intro i smaller
      exact standalone_cfg_core_row_ordered bound (i + 1) (by omega)
    · intro i j before upper a first b second
      have one := standalone_cfg_core_row_window bound (i + 1) (by omega) a first
      have two := standalone_cfg_core_row_window bound (j + 1) (by omega) b second
      have between := Nat.mul_le_mul_right (standaloneCfgWidth bound)
        (show 3 * (i + 1 + 1) ≤ 3 * (j + 1) from by omega)
      omega
  · apply standalone_cfg_range_flatmap_order
    · intro i smaller
      exact standalone_cfg_output_row_ordered bound (i + 1) (by omega)
    · intro i j before upper a first b second
      have one := standalone_cfg_output_row_window bound (i + 1) (by omega) a first
      have two := standalone_cfg_output_row_window bound (j + 1) (by omega) b second
      have between := Nat.mul_le_mul_right (standaloneCfgWidth bound)
        (show 3 * (i + 1 + 1) ≤ 3 * (j + 1) from by omega)
      omega
  · intro a first b second
    obtain ⟨i, iBound, atCore⟩ := List.mem_flatMap.mp first
    obtain ⟨j, jBound, atOutput⟩ := List.mem_flatMap.mp second
    have iSmall := List.mem_range.mp iBound
    have jSmall := List.mem_range.mp jBound
    have one := standalone_cfg_core_row_window bound (i + 1) (by omega) a atCore
    have two := standalone_cfg_output_row_window bound (j + 1) (by omega) b atOutput
    have between := Nat.mul_le_mul_right (standaloneCfgWidth bound)
      (show 3 * (i + 1 + 1) ≤ 3 * (bound + 1) from by omega)
    omega

end ReducibleFlow.Formal

