module

import LNF.CostSums

@[expose] public section

/-! The frozen-table scan in CPython 3.9.25 Objects/setobject.c,
setiter_iternext. NULL and dummy entries are distinct physical slots.
The suffix denotes table[si_pos .. mask]; no list traversal is charged as
a replacement implementation. next expands the literal array-index loop.
Slot inspections and next calls are counted separately. Allocation, GC,
reference-count callbacks and machine/interpreter costs are not included.
See PYTHON_SET_ITERATOR_REVIEW.md for source and binary provenance. -/

set_option autoImplicit false
namespace LNF
universe u
variable {V : Type u}

inductive PythonSetSlot (V : Type u) where
  | empty
  | dummy
  | active (key : V)
  deriving DecidableEq

def pythonSetSlotKey : PythonSetSlot V → Option V
  | .empty | .dummy => none
  | .active key => some key

def pythonSetKeys (table : List (PythonSetSlot V)) : List V :=
  table.filterMap pythonSetSlotKey

structure PythonSetNextResult (V : Type u) where
  key : Option V
  remaining : List (PythonSetSlot V)
  inspected : Nat

def pythonSetNextScan : List (PythonSetSlot V) → PythonSetNextResult V
  | [] => ⟨none, [], 0⟩
  | .empty :: rest | .dummy :: rest =>
      let tail := pythonSetNextScan rest
      ⟨tail.key, tail.remaining, tail.inspected + 1⟩
  | .active key :: rest => ⟨some key, rest, 1⟩

/-- On exhaustion the C code still assigns si_pos = i+1, then detaches
si_set. It does not read an out-of-bounds slot at i=mask+1. -/
def pythonSetNextPosition (position : Nat) (scan : PythonSetNextResult V) : Nat :=
  position + scan.inspected + (if scan.key.isNone then 1 else 0)

theorem pythonSetNextScan_partition (table : List (PythonSetSlot V)) :
    table.length = (pythonSetNextScan table).inspected + (pythonSetNextScan table).remaining.length ∧
    pythonSetKeys table = (pythonSetNextScan table).key.toList ++ pythonSetKeys (pythonSetNextScan table).remaining := by
  induction table with
  | nil => exact ⟨rfl, rfl⟩
  | cons slot rest ih =>
    cases slot with
    | empty | dummy =>
      constructor
      · simp only [pythonSetNextScan, List.length_cons]
        have size := ih.1
        omega
      · simpa only [pythonSetNextScan, pythonSetKeys, List.filterMap_cons, pythonSetSlotKey] using ih.2
    | active key => exact ⟨by simp [pythonSetNextScan, Nat.add_comm], rfl⟩

theorem pythonSetNextScan_none (table : List (PythonSetSlot V))
    (done : (pythonSetNextScan table).key = none) :
    (pythonSetNextScan table).remaining = [] ∧ (pythonSetNextScan table).inspected = table.length := by
  induction table with
  | nil => exact ⟨rfl, rfl⟩
  | cons slot rest ih =>
    cases slot with
    | empty | dummy =>
      have tail := ih done
      exact ⟨tail.1, by simpa only [pythonSetNextScan, List.length_cons] using congrArg Nat.succ tail.2⟩
    | active key => cases done

theorem pythonSetNextScan_work (table : List (PythonSetSlot V)) :
    (pythonSetNextScan table).inspected ≤ table.length := by
  have partition := (pythonSetNextScan_partition table).1
  omega

structure PythonSetScan (V : Type u) where
  keys : List V
  inspected : Nat
  calls : Nat
  exhausted : Bool

/-- A callback returning false aborts immediately after the yielded key.
True consumes the next iterator call. Only exhaustion makes a final
unsuccessful call. This is an expansion of repeated nextScan calls. -/
def pythonSetCheckedScan (check : V → Bool) : List (PythonSetSlot V) → PythonSetScan V
  | [] => ⟨[], 0, 1, true⟩
  | .empty :: rest | .dummy :: rest =>
      let tail := pythonSetCheckedScan check rest
      ⟨tail.keys, tail.inspected + 1, tail.calls, tail.exhausted⟩
  | .active key :: rest =>
      if check key then
        let tail := pythonSetCheckedScan check rest
        ⟨key :: tail.keys, tail.inspected + 1, tail.calls + 1, tail.exhausted⟩
      else ⟨[key], 1, 1, false⟩

theorem pythonSetCheckedScan_next (check : V → Bool) (table : List (PythonSetSlot V)) :
    pythonSetCheckedScan check table =
      match (pythonSetNextScan table).key with
      | none => ⟨[], (pythonSetNextScan table).inspected, 1, true⟩
      | some key =>
          if check key then
            let tail := pythonSetCheckedScan check (pythonSetNextScan table).remaining
            ⟨key :: tail.keys, (pythonSetNextScan table).inspected + tail.inspected,
              tail.calls + 1, tail.exhausted⟩
          else ⟨[key], (pythonSetNextScan table).inspected, 1, false⟩ := by
  induction table with
  | nil => rfl
  | cons slot rest ih =>
    cases slot with
    | active key => simp [pythonSetCheckedScan, pythonSetNextScan, Nat.add_comm]
    | empty | dummy =>
      rw [pythonSetCheckedScan, ih]
      cases keyEq : (pythonSetNextScan rest).key with
      | none => simp [pythonSetNextScan, keyEq]
      | some key =>
        by_cases passed : check key = true <;>
          simp [pythonSetNextScan, keyEq, passed, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem pythonSetCheckedScan_work (check : V → Bool) (table : List (PythonSetSlot V)) :
    (pythonSetCheckedScan check table).inspected ≤ table.length := by
  induction table with
  | nil => exact Nat.le_refl 0
  | cons slot rest ih =>
    cases slot with
    | empty | dummy => exact Nat.succ_le_succ ih
    | active key =>
      by_cases passed : check key = true
      · simpa only [pythonSetCheckedScan, ite_eq_left passed, List.length_cons] using Nat.succ_le_succ ih
      · simp [pythonSetCheckedScan, passed]

theorem pythonSetCheckedScan_calls (check : V → Bool) (table : List (PythonSetSlot V)) :
    (pythonSetCheckedScan check table).calls =
      (pythonSetCheckedScan check table).keys.length + (if (pythonSetCheckedScan check table).exhausted then 1 else 0) := by
  induction table with
  | nil => rfl
  | cons slot rest ih =>
    cases slot with
    | empty | dummy => exact ih
    | active key =>
      by_cases passed : check key = true
      · simp only [pythonSetCheckedScan, ite_eq_left passed, List.length_cons]
        omega
      · simp [pythonSetCheckedScan, passed]

theorem pythonSetCheckedScan_success (check : V → Bool) (table : List (PythonSetSlot V))
    (done : (pythonSetCheckedScan check table).exhausted = true) :
    (pythonSetCheckedScan check table).inspected = table.length ∧
      (pythonSetCheckedScan check table).keys = pythonSetKeys table := by
  induction table with
  | nil => exact ⟨rfl, rfl⟩
  | cons slot rest ih =>
    cases slot with
    | empty | dummy =>
      have tail := ih done
      exact ⟨by simpa only [pythonSetCheckedScan, List.length_cons] using congrArg Nat.succ tail.1, tail.2⟩
    | active key =>
      by_cases passed : check key = true
      · have tailDone : (pythonSetCheckedScan check rest).exhausted = true := by
          simpa only [pythonSetCheckedScan, ite_eq_left passed] using done
        have tail := ih tailDone
        constructor
        · simpa only [pythonSetCheckedScan, ite_eq_left passed, List.length_cons] using congrArg Nat.succ tail.1
        · simpa only [pythonSetCheckedScan, ite_eq_left passed, pythonSetKeys, List.filterMap_cons, pythonSetSlotKey] using congrArg (List.cons key) tail.2
      · simp only [pythonSetCheckedScan, ite_eq_right passed, Bool.false_eq_true] at done

theorem pythonSetCheckedScan_prefix (check : V → Bool) (table : List (PythonSetSlot V)) :
    ∃ suffix, (pythonSetCheckedScan check table).keys ++ suffix = pythonSetKeys table := by
  induction table with
  | nil => exact ⟨[], rfl⟩
  | cons slot rest ih =>
    cases slot with
    | empty | dummy => exact ih
    | active key =>
      by_cases passed : check key = true
      · obtain ⟨suffix, same⟩ := ih
        exact ⟨suffix, by simpa only [pythonSetCheckedScan, ite_eq_left passed, List.cons_append,
          pythonSetKeys, List.filterMap_cons, pythonSetSlotKey] using congrArg (List.cons key) same⟩
      · exact ⟨pythonSetKeys rest, by simp [pythonSetCheckedScan, passed, pythonSetKeys, pythonSetSlotKey]⟩

theorem pythonSetCheckedScan_rejected (check : V → Bool) (table : List (PythonSetSlot V))
    (rejected : (pythonSetCheckedScan check table).exhausted = false) :
    ∃ before key, (pythonSetCheckedScan check table).keys = before ++ [key] ∧
      check key = false ∧ ∀ earlier, earlier ∈ before → check earlier = true := by
  induction table with
  | nil => cases rejected
  | cons slot rest ih =>
    cases slot with
    | empty | dummy => exact ih rejected
    | active key =>
      by_cases passed : check key = true
      · have tailRejected : (pythonSetCheckedScan check rest).exhausted = false := by
          simpa only [pythonSetCheckedScan, ite_eq_left passed] using rejected
        obtain ⟨before, last, same, failed, prior⟩ := ih tailRejected
        refine ⟨key :: before, last, ?_, failed, ?_⟩
        · simpa only [pythonSetCheckedScan, ite_eq_left passed, List.cons_append] using congrArg (List.cons key) same
        · intro earlier included
          rcases List.mem_cons.mp included with rfl | member
          · exact passed
          · exact prior earlier member
      · exact ⟨[], key, by simp [pythonSetCheckedScan, passed], Bool.eq_false_iff.mpr passed, by simp⟩

theorem pythonSetKeys_length (table : List (PythonSetSlot V)) :
    (pythonSetKeys table).length ≤ table.length := List.length_filterMap_le _ _

def pythonSetFullScan (table : List (PythonSetSlot V)) : PythonSetScan V :=
  pythonSetCheckedScan (fun _ => true) table

theorem pythonSetFullScan_value (table : List (PythonSetSlot V)) :
    (pythonSetFullScan table).keys = pythonSetKeys table ∧
    (pythonSetFullScan table).inspected = table.length ∧
    (pythonSetFullScan table).calls = (pythonSetKeys table).length + 1 ∧
    (pythonSetFullScan table).exhausted = true := by
  have done : (pythonSetFullScan table).exhausted = true := by
    induction table with
    | nil => rfl
    | cons slot rest ih => cases slot <;> simpa [pythonSetFullScan, pythonSetCheckedScan] using ih
  have complete := pythonSetCheckedScan_success (fun _ : V => true) table done
  change (pythonSetFullScan table).inspected = table.length ∧
    (pythonSetFullScan table).keys = pythonSetKeys table at complete
  have calls := pythonSetCheckedScan_calls (fun _ : V => true) table
  change (pythonSetFullScan table).calls = (pythonSetFullScan table).keys.length +
    (if (pythonSetFullScan table).exhausted then 1 else 0) at calls
  simp only [done, complete.2, ite_true] at calls
  exact ⟨complete.2, complete.1, calls, done⟩

end LNF
