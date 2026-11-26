module
public import OeisPointedRootReachExports
public import ArithmeticPartitionUniqueness

@[expose] public section

/-! Literal _partitions(n,maxpart): zero yields one empty word; otherwise
first ranges in descending min(n,maxpart)..1 and recurses on n-first,
with maxpart=first. Termination decreases the actual original n. -/
namespace ReducibleFlow.Formal

def pythonPartitionsSource (n maxpart : Nat) : List (List Nat) :=
  if n = 0 then [[]] else
    (List.finRange (min n maxpart)).reverse.flatMap (fun index =>
      let first := index.val + 1
      (pythonPartitionsSource (n - first) first).map (fun rest => first :: rest))
termination_by n
decreasing_by
  have bounded := index.isLt
  have within := Nat.min_le_left n maxpart
  omega

def PythonDescendingPartition (n maxpart : Nat) (word : List Nat) : Prop :=
  word.sum = n ∧ (∀ value, value ∈ word → 0 < value ∧ value ≤ maxpart) ∧ word.Pairwise (fun a b => b ≤ a)

theorem python_partitions_source_zero (maxpart : Nat) : pythonPartitionsSource 0 maxpart = [[]] := by
  rw [pythonPartitionsSource, ite_eq_left rfl]

theorem python_partitions_source_positive (n maxpart : Nat) (positive : 0 < n) :
    pythonPartitionsSource n maxpart =
      (List.finRange (min n maxpart)).reverse.flatMap (fun index =>
        (pythonPartitionsSource (n - (index.val + 1)) (index.val + 1)).map (fun rest => (index.val + 1) :: rest)) := by
  rw [pythonPartitionsSource, ite_eq_right (Nat.ne_of_gt positive)]

theorem python_partitions_source_sound (n maxpart : Nat) (word : List Nat) (member : word ∈ pythonPartitionsSource n maxpart) :
    PythonDescendingPartition n maxpart word := by
  induction n using Nat.strongRecOn generalizing maxpart word with
  | ind n ih =>
    by_cases empty : n = 0
    · subst n
      rw [python_partitions_source_zero] at member
      have same := List.mem_singleton.mp member
      subst word
      exact ⟨rfl, fun _ absent => False.elim (List.not_mem_nil absent), List.Pairwise.nil⟩
    · rw [python_partitions_source_positive n maxpart (Nat.pos_of_ne_zero empty)] at member
      obtain ⟨index, _, inrow⟩ := List.mem_flatMap.mp member
      obtain ⟨rest, tail, same⟩ := List.mem_map.mp inrow
      subst word
      have indexBound := index.isLt
      have firstN : index.val + 1 ≤ n := by have within := Nat.min_le_left n maxpart; omega
      have firstMax : index.val + 1 ≤ maxpart := by have within := Nat.min_le_right n maxpart; omega
      have smaller : n - (index.val + 1) < n := by omega
      have exactTail := ih _ smaller (index.val + 1) rest tail
      refine ⟨?_, ?_, ?_⟩
      · change index.val + 1 + rest.sum = n
        rw [exactTail.1]
        omega
      · intro value present
        rcases List.mem_cons.mp present with atFirst | inTail
        · subst value
          exact ⟨Nat.zero_lt_succ _, firstMax⟩
        · exact ⟨(exactTail.2.1 value inTail).1, Nat.le_trans (exactTail.2.1 value inTail).2 firstMax⟩
      · exact List.pairwise_cons.mpr ⟨fun value present => (exactTail.2.1 value present).2, exactTail.2.2⟩

theorem python_partitions_source_complete (n maxpart : Nat) (word : List Nat) (valid : PythonDescendingPartition n maxpart word) :
    word ∈ pythonPartitionsSource n maxpart := by
  induction n using Nat.strongRecOn generalizing maxpart word with
  | ind n ih =>
    cases word with
    | nil =>
      have empty : n = 0 := valid.1.symm
      subst n
      rw [python_partitions_source_zero]
      exact List.mem_singleton.mpr rfl
    | cons first rest =>
      have head := valid.2.1 first (List.mem_cons_self)
      have total : first + rest.sum = n := valid.1
      have positive : 0 < n := by omega
      have firstN : first ≤ n := by omega
      have firstMin : first ≤ min n maxpart := Nat.le_min.mpr ⟨firstN, head.2⟩
      let index : Fin (min n maxpart) := ⟨first - 1, by omega⟩
      have recovered : index.val + 1 = first := Nat.sub_add_cancel head.1
      have tail : PythonDescendingPartition (n - first) first rest := by
        refine ⟨by omega, ?_, (List.pairwise_cons.mp valid.2.2).2⟩
        intro value present
        exact ⟨(valid.2.1 value (List.mem_cons_of_mem first present)).1,
          (List.pairwise_cons.mp valid.2.2).1 value present⟩
      have included := ih (n - first) (by omega) first rest tail
      rw [python_partitions_source_positive n maxpart positive]
      apply List.mem_flatMap.mpr
      refine ⟨index, List.mem_reverse.mpr (List.mem_finRange index), ?_⟩
      rw [recovered]
      exact List.mem_map.mpr ⟨rest, included, rfl⟩

theorem python_partitions_source_support_iff (n maxpart : Nat) (word : List Nat) :
    word ∈ pythonPartitionsSource n maxpart ↔ PythonDescendingPartition n maxpart word :=
  ⟨python_partitions_source_sound n maxpart word, python_partitions_source_complete n maxpart word⟩

end ReducibleFlow.Formal

