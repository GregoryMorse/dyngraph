module

public import LNF.PythonSetAllocation
public import LNF.PythonSetIterator

@[expose] public section

/-! Source metadata projection for successful CPython 3.9.25 set add and
discard branches. Discard writes a dummy, decrements used, and retains
fill/capacity. A virgin-slot add increments both counts and uses the
literal fill*5 < mask*3 resize guard and 2/4-used minimum. Branch events
record source control, not a supplied density or wanted cost certificate.
Lookup, complete rehash, heap realization, word/ENOMEM and GC costs remain
separate. The derived capacity depends on the computed historical peak. -/

set_option autoImplicit false
namespace LNF
universe u
variable {V : Type u}

def pythonSetDiscardSlot (table : List (PythonSetSlot V)) (index : Nat) : List (PythonSetSlot V) :=
  table.set index .dummy

theorem pythonSetDiscardSlot_length (table : List (PythonSetSlot V)) (index : Nat) :
    (pythonSetDiscardSlot table index).length = table.length := by
  induction table generalizing index with
  | nil => cases index <;> rfl
  | cons slot rest ih =>
    cases index with
    | zero => rfl
    | succ index => simpa only [pythonSetDiscardSlot, List.set, List.length_cons] using congrArg Nat.succ (ih index)

theorem pythonSetDiscardSlot_split (before after : List (PythonSetSlot V)) (key : V) :
    pythonSetDiscardSlot (before ++ .active key :: after) before.length = before ++ .dummy :: after := by
  induction before with
  | nil => rfl
  | cons slot rest ih =>
    simpa only [pythonSetDiscardSlot, List.cons_append, List.length_cons, List.set] using congrArg (List.cons slot) ih

def pythonSetFilledSlots : List (PythonSetSlot V) → Nat
  | [] => 0
  | .empty :: rest => pythonSetFilledSlots rest
  | .dummy :: rest | .active _ :: rest => pythonSetFilledSlots rest + 1

theorem pythonSetFilledSlots_append (first second : List (PythonSetSlot V)) :
    pythonSetFilledSlots (first ++ second) = pythonSetFilledSlots first + pythonSetFilledSlots second := by
  induction first with
  | nil => simp only [List.nil_append, pythonSetFilledSlots, Nat.zero_add]
  | cons slot rest ih => cases slot <;> simp only [List.cons_append, pythonSetFilledSlots, ih] <;> omega

theorem pythonSetFilledSlots_length (table : List (PythonSetSlot V)) :
    pythonSetFilledSlots table ≤ table.length := by
  induction table with
  | nil => exact Nat.le_refl 0
  | cons slot rest ih => cases slot <;> simp only [pythonSetFilledSlots, List.length_cons] <;> omega

theorem pythonSetFilledSlots_virgin (table : List (PythonSetSlot V))
    (space : pythonSetFilledSlots table < table.length) : PythonSetSlot.empty ∈ table := by
  induction table with
  | nil => cases Nat.not_lt_zero _ space
  | cons slot rest ih =>
    cases slot with
    | empty => exact List.mem_cons_self
    | dummy | active key =>
      have smaller : pythonSetFilledSlots rest < rest.length := by
        simpa only [pythonSetFilledSlots, List.length_cons, Nat.add_lt_add_iff_right] using space
      exact List.mem_cons_of_mem _ (ih smaller)

theorem pythonSetDiscardSlot_counts (before after : List (PythonSetSlot V)) (key : V) :
    (pythonSetKeys (before ++ .active key :: after)).length =
      (pythonSetKeys (pythonSetDiscardSlot (before ++ .active key :: after) before.length)).length + 1 ∧
    pythonSetFilledSlots (pythonSetDiscardSlot (before ++ .active key :: after) before.length) =
      pythonSetFilledSlots (before ++ .active key :: after) := by
  rw [pythonSetDiscardSlot_split]
  constructor
  · simp only [pythonSetKeys, List.filterMap_append, List.filterMap_cons, pythonSetSlotKey,
      List.length_append, List.length_cons]
    omega
  · simp only [pythonSetFilledSlots_append, pythonSetFilledSlots]

structure PythonSetMetadata where
  capacity : Nat
  used : Nat
  filled : Nat
  deriving DecidableEq

inductive PythonSetMutationBranch where
  | addExisting
  | discardMissing
  | discardFound
  | addUnused
  deriving DecidableEq

def pythonSetMetadataStep (state : PythonSetMetadata) : PythonSetMutationBranch → PythonSetMetadata
  | .addExisting | .discardMissing => state
  | .discardFound => { state with used := state.used - 1 }
  | .addUnused =>
      let used := state.used + 1
      let filled := state.filled + 1
      if filled * 5 < (state.capacity - 1) * 3 then
        ⟨state.capacity, used, filled⟩
      else
        ⟨(pythonSetAllocationSize (pythonSetAddMinimum used)).1, used, used⟩

theorem pythonSetMetadataStep_discard (state : PythonSetMetadata) :
    (pythonSetMetadataStep state .discardFound).capacity = state.capacity ∧
    (pythonSetMetadataStep state .discardFound).filled = state.filled ∧
    (pythonSetMetadataStep state .discardFound).used = state.used - 1 := ⟨rfl, rfl, rfl⟩

theorem pythonSetMetadataStep_capacity (state : PythonSetMetadata) (branch : PythonSetMutationBranch) :
    (pythonSetMetadataStep state branch).capacity ≤
      max state.capacity (8 + 8 * (pythonSetMetadataStep state branch).used) := by
  cases branch with
  | addExisting | discardMissing | discardFound => exact Nat.le_max_left _ _
  | addUnused =>
    by_cases stay : (state.filled + 1) * 5 < (state.capacity - 1) * 3
    · simpa only [pythonSetMetadataStep, ite_eq_left stay] using Nat.le_max_left state.capacity (8 + 8 * (state.used + 1))
    · simpa only [pythonSetMetadataStep, ite_eq_right stay] using
        Nat.le_trans (pythonSetAddAllocation_bound (state.used + 1)) (Nat.le_max_right state.capacity _)

def PythonSetMetadataValid (state : PythonSetMetadata) : Prop :=
  state.used ≤ state.filled ∧ state.filled < state.capacity ∧ 8 ≤ state.capacity

theorem pythonSetMetadataStep_valid (state : PythonSetMetadata) (branch : PythonSetMutationBranch)
    (valid : PythonSetMetadataValid state) : PythonSetMetadataValid (pythonSetMetadataStep state branch) := by
  rcases valid with ⟨used, filled, size⟩
  cases branch with
  | addExisting | discardMissing => exact ⟨used, filled, size⟩
  | discardFound => exact ⟨by change state.used - 1 ≤ state.filled; omega, filled, size⟩
  | addUnused =>
    by_cases stay : (state.filled + 1) * 5 < (state.capacity - 1) * 3
    · simp only [PythonSetMetadataValid, pythonSetMetadataStep, ite_eq_left stay]
      exact ⟨by omega, by omega, size⟩
    · have allocated := pythonSetAllocationSize_bounds (pythonSetAddMinimum (state.used + 1))
      have minimum := (pythonSetAddMinimum_bounds (state.used + 1)).1
      simp only [PythonSetMetadataValid, pythonSetMetadataStep, ite_eq_right stay]
      exact ⟨Nat.le_refl _, Nat.lt_of_le_of_lt minimum allocated.1, allocated.2.1⟩

structure PythonSetMetadataHistory where
  finalState : PythonSetMetadata
  peakUsed : Nat

def pythonSetMetadataWalk (state : PythonSetMetadata) : List PythonSetMutationBranch → PythonSetMetadataHistory
  | [] => ⟨state, state.used⟩
  | branch :: rest =>
      let tail := pythonSetMetadataWalk (pythonSetMetadataStep state branch) rest
      ⟨tail.finalState, max state.used tail.peakUsed⟩

theorem pythonSetMetadataWalk_peak (state : PythonSetMetadata) (branches : List PythonSetMutationBranch) :
    state.used ≤ (pythonSetMetadataWalk state branches).peakUsed ∧
    (pythonSetMetadataWalk state branches).finalState.used ≤ (pythonSetMetadataWalk state branches).peakUsed := by
  induction branches generalizing state with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons branch rest ih =>
    have tail := ih (pythonSetMetadataStep state branch)
    exact ⟨Nat.le_max_left _ _, Nat.le_trans tail.2 (Nat.le_max_right _ _)⟩

theorem pythonSetMetadataWalk_capacity (state : PythonSetMetadata) (branches : List PythonSetMutationBranch) :
    (pythonSetMetadataWalk state branches).finalState.capacity ≤
      max state.capacity (8 + 8 * (pythonSetMetadataWalk state branches).peakUsed) := by
  induction branches generalizing state with
  | nil => exact Nat.le_max_left _ _
  | cons branch rest ih =>
    have tail := ih (pythonSetMetadataStep state branch)
    have peak := (pythonSetMetadataWalk_peak (pythonSetMetadataStep state branch) rest).1
    have step := pythonSetMetadataStep_capacity state branch
    change (pythonSetMetadataWalk (pythonSetMetadataStep state branch) rest).finalState.capacity ≤
      max state.capacity (8 + 8 * max state.used (pythonSetMetadataWalk (pythonSetMetadataStep state branch) rest).peakUsed)
    omega

theorem pythonSetMetadataWalk_valid (state : PythonSetMetadata) (branches : List PythonSetMutationBranch)
    (valid : PythonSetMetadataValid state) : PythonSetMetadataValid (pythonSetMetadataWalk state branches).finalState := by
  induction branches generalizing state with
  | nil => exact valid
  | cons branch rest ih => exact ih _ (pythonSetMetadataStep_valid state branch valid)

def pythonSetMetadataHistory (branches : List PythonSetMutationBranch) : PythonSetMetadataHistory :=
  pythonSetMetadataWalk ⟨8, 0, 0⟩ branches

theorem pythonSetMetadataHistory_capacity (branches : List PythonSetMutationBranch) :
    (pythonSetMetadataHistory branches).finalState.capacity ≤ 8 + 8 * (pythonSetMetadataHistory branches).peakUsed := by
  have derived := pythonSetMetadataWalk_capacity ⟨8, 0, 0⟩ branches
  change (pythonSetMetadataHistory branches).finalState.capacity ≤
    max 8 (8 + 8 * (pythonSetMetadataHistory branches).peakUsed) at derived
  exact Nat.le_trans derived (Nat.max_le.mpr ⟨by omega, Nat.le_refl _⟩)

theorem pythonSetMetadataHistory_valid (branches : List PythonSetMutationBranch) :
    PythonSetMetadataValid (pythonSetMetadataHistory branches).finalState :=
  pythonSetMetadataWalk_valid ⟨8, 0, 0⟩ branches (by simp [PythonSetMetadataValid])

end LNF
