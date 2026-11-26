module
public import PythonPartitionSource

@[expose] public section

/-! Every actual descending source word occurs once. _parts reverses
exactly these words, preserving original tuple order, support and zeros. -/
namespace ReducibleFlow.Formal

theorem python_partitions_source_nodup (n maxpart : Nat) : (pythonPartitionsSource n maxpart).Nodup := by
  induction n using Nat.strongRecOn generalizing maxpart with
  | ind n ih =>
    by_cases empty : n = 0
    · subst n
      rw [python_partitions_source_zero]
      exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
    · rw [python_partitions_source_positive n maxpart (Nat.pos_of_ne_zero empty)]
      apply flatMap_nodup_on (List.pairwise_reverse.mpr ((List.nodup_finRange _).imp (fun different => Ne.symm different)))
      · intro index
        have bounded := index.isLt
        have within := Nat.min_le_left n maxpart
        apply nodup_map_on (ih (n - (index.val + 1)) (by omega) (index.val + 1))
        intro first _ second _ same
        exact (List.cons.inj same).2
      · intro first _ second _ different x inFirst y inSecond same
        obtain ⟨left, _, leftEq⟩ := List.mem_map.mp inFirst
        obtain ⟨right, _, rightEq⟩ := List.mem_map.mp inSecond
        have heads := (List.cons.inj (leftEq.trans (same.trans rightEq.symm))).1
        exact different (Fin.ext (by omega))

def pythonPartsSource (n : Nat) : List (List Nat) := (pythonPartitionsSource n n).map List.reverse

def PythonAscendingPartition (n : Nat) (word : List Nat) : Prop :=
  word.sum = n ∧ (∀ value, value ∈ word → 0 < value) ∧ word.Pairwise (· ≤ ·)

theorem python_parts_source_nodup (n : Nat) : (pythonPartsSource n).Nodup := by
  apply nodup_map_on (python_partitions_source_nodup n n)
  intro first _ second _ same
  have back := congrArg List.reverse same
  simpa only [List.reverse_reverse] using back

theorem python_parts_source_support_iff (n : Nat) (word : List Nat) :
    word ∈ pythonPartsSource n ↔ PythonAscendingPartition n word := by
  constructor
  · intro member
    obtain ⟨old, present, same⟩ := List.mem_map.mp member
    have valid := python_partitions_source_sound n n old present
    subst word
    refine ⟨?_, ?_, ?_⟩
    · rw [List.sum_reverse, valid.1]
    · intro value member
      exact (valid.2.1 value (List.mem_reverse.mp member)).1
    · exact List.pairwise_reverse.mpr valid.2.2
  · intro valid
    have bounded : ∀ value, value ∈ word → value ≤ n := by
      intro value present
      rw [← valid.1]
      have memberBound : ∀ values : List Nat, ∀ value, value ∈ values → value ≤ values.sum := by
        intro values
        induction values with
        | nil => intro value absent; exact False.elim (List.not_mem_nil absent)
        | cons head values ih =>
          intro value member
          rcases List.mem_cons.mp member with first | later
          · subst value; exact Nat.le_add_right _ _
          · exact Nat.le_trans (ih value later) (Nat.le_add_left _ _)
      exact memberBound word value present
    have descending : PythonDescendingPartition n n word.reverse := by
      refine ⟨?_, ?_, List.pairwise_reverse.mpr valid.2.2⟩
      · rw [List.sum_reverse, valid.1]
      · intro value present
        have old := List.mem_reverse.mp present
        exact ⟨valid.2.1 value old, bounded value old⟩
    exact List.mem_map.mpr ⟨word.reverse, python_partitions_source_complete n n _ descending, List.reverse_reverse _⟩

theorem python_parts_source_zero : pythonPartsSource 0 = [[]] := by
  rw [pythonPartsSource, python_partitions_source_zero]
  rfl

theorem python_parts_source_exact_reverse (n : Nat) :
    pythonPartsSource n = (pythonPartitionsSource n n).map List.reverse := rfl

end ReducibleFlow.Formal

