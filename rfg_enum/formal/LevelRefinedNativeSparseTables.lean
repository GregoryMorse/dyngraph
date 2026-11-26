module
public import LevelRefinedNativeBaseCoefficients

@[expose] public section

/-! Genuine nonzero tables preserve every ORIGINAL coefficient and recover
the displayed sparse singleton base, rather than identifying distinct formats. -/
namespace ReducibleFlow.Formal

def levelRefinedNativeSparseTable (parentSize mu chi : Nat) (parentReturn : Bool) :
    List (LevelFiniteRefinedKey parentSize chi × Nat) :=
  (levelRefinedNativeTable parentSize mu chi parentReturn).filter (fun entry => decide (entry.2 ≠ 0))

theorem level_refined_native_table_nodup (parentSize mu chi : Nat) (parentReturn : Bool) :
    (levelRefinedNativeTable parentSize mu chi parentReturn).Nodup :=
  List.Pairwise.of_map Prod.fst (fun _ _ different same => different (congrArg Prod.fst same))
    (level_refined_native_table_key_nodup parentSize mu chi parentReturn)

theorem level_refined_native_sparse_table_nodup (parentSize mu chi : Nat) (parentReturn : Bool) :
    (levelRefinedNativeSparseTable parentSize mu chi parentReturn).Nodup :=
  (level_refined_native_table_nodup parentSize mu chi parentReturn).sublist List.filter_sublist

theorem level_refined_native_sparse_entry (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) (value : Nat) :
    (key, value) ∈ levelRefinedNativeSparseTable parentSize mu chi parentReturn ↔
      value = levelRefinedNativeCoefficient parentSize mu chi parentReturn key ∧ value ≠ 0 := by
  simp only [levelRefinedNativeSparseTable, List.mem_filter, decide_eq_true_eq, level_refined_native_table_entry]

theorem level_refined_native_sparse_original_coefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) (value : Nat) :
    (key, value) ∈ levelRefinedNativeSparseTable parentSize mu chi parentReturn ↔
      value = levelNumericMarkedCoefficient parentSize mu chi parentReturn
        (levelFiniteRefinedEntry key) (levelFiniteRefinedHistogram key) (levelFiniteRefinedReturn key) ∧ value ≠ 0 := by
  rw [level_refined_native_sparse_entry, level_refined_native_coefficient_correct]

theorem level_refined_native_sparse_invalid (parentSize mu chi : Nat) (parentReturn : Bool)
    (invalid : ¬ mu + chi + bitValue parentReturn ≤ parentSize) :
    levelRefinedNativeSparseTable parentSize mu chi parentReturn = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨key, value⟩ member
  obtain ⟨count, positive⟩ := (level_refined_native_sparse_entry parentSize mu chi parentReturn key value).mp member
  rw [level_refined_native_coefficient_invalid parentSize mu chi parentReturn key invalid] at count
  exact positive count

theorem level_refined_native_sparse_weight_sum (parentSize mu chi : Nat) (parentReturn : Bool) :
    ((levelRefinedNativeSparseTable parentSize mu chi parentReturn).map Prod.snd).sum =
      ((levelRefinedNativeTable parentSize mu chi parentReturn).map Prod.snd).sum := by
  have preserve : ∀ rows : List (LevelFiniteRefinedKey parentSize chi × Nat),
      ((rows.filter (fun entry => decide (entry.2 ≠ 0))).map Prod.snd).sum = (rows.map Prod.snd).sum := by
    intro rows
    induction rows with
    | nil => rfl
    | cons entry rows ih =>
      simp only [decide_not] at ih
      by_cases zero : entry.2 = 0 <;> simp [zero, ih]
  exact preserve _

theorem level_refined_native_sparse_total (parentSize mu chi : Nat) (parentReturn : Bool) :
    ((levelRefinedNativeSparseTable parentSize mu chi parentReturn).map Prod.snd).sum =
      levelRefinedNativeTotal parentSize mu chi parentReturn := by
  by_cases guard : mu + chi + bitValue parentReturn ≤ parentSize
  · rw [level_refined_native_sparse_weight_sum, levelRefinedNativeTotal, ite_eq_left guard]
  · rw [level_refined_native_sparse_invalid parentSize mu chi parentReturn guard,
      level_refined_native_total_invalid parentSize mu chi parentReturn guard]
    rfl

theorem level_refined_native_sparse_base :
    levelRefinedNativeSparseTable 0 0 0 false = [(levelFiniteRefinedKeyZero 0 0, 1)] := by
  let table := levelRefinedNativeSparseTable 0 0 0 false
  let entry := (levelFiniteRefinedKeyZero 0 0, 1)
  have member : entry ∈ table :=
    (level_refined_native_sparse_entry 0 0 0 false _ 1).mpr ⟨level_refined_native_base_one.symm, by decide⟩
  have unique : ∀ candidate, candidate ∈ table → candidate = entry := by
    rintro ⟨key, value⟩ hit
    obtain ⟨count, positive⟩ := (level_refined_native_sparse_entry 0 0 0 false key value).mp hit
    by_cases zero : key = levelFiniteRefinedKeyZero 0 0
    · rw [zero, level_refined_native_base_one] at count
      exact Prod.ext zero count
    · rw [level_refined_native_base_zero key zero] at count
      exact False.elim (positive count)
  have bound := (level_refined_native_sparse_table_nodup 0 0 0 false).length_le_of_subset
    (fun candidate hit => List.mem_singleton.mpr (unique candidate hit))
  have positive := List.length_pos_of_mem member
  have size : table.length = 1 := by
    change table.length ≤ 1 at bound
    omega
  obtain ⟨point, listed⟩ := List.length_eq_one_iff.mp size
  have same : point = entry := unique point (by rw [listed]; exact List.mem_singleton.mpr rfl)
  exact listed.trans (congrArg (fun value => [value]) same)

theorem level_refined_native_sparse_empty_base :
    (levelRefinedNativeSparseTable 0 0 0 false).map (fun entry => ((), entry.2)) = [((), 1)] := by
  rw [level_refined_native_sparse_base]
  rfl

end ReducibleFlow.Formal

