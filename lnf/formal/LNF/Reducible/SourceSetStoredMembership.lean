module

public import LNF.Reducible.SourceSetStoredHistory

public section

/-! Logical key changes through the SAME stored-field call, including resize.
This supplies the local membership law needed by literal graph dictionary
receivers. Neither the accepted lookup answer nor final key set is assumed.
Concrete integer/object/type/heap/equality implementation remains separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem sourceSetMutationCallRun_membership (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat)
    (malloc : Nat → Option Nat) (query : V) (identity : Nat) (objectValue : Nat → V) (object : objectValue identity = query)
    {adding : Bool} {state result : SourceSetArrayState V} {branch : PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetMutationCallRun elementBytes hash hashWord malloc query identity adding state (some branch) result cost)
    (allocation : SourceSetArrayAllocationValid elementBytes state)
    (invariant : SourceSetProbeInvariant state.entries state.tableBits hash hashWord objectValue) (key : V) :
    key ∈ sourceSetProbeKeys result.entries ↔
      if adding then key = query ∨ key ∈ sourceSetProbeKeys state.entries else key ∈ sourceSetProbeKeys state.entries ∧ key ≠ query := by
  cases run with
  | addExisting lookup =>
    have changeKeys := sourceSetProbeAddSlots_membership state.entries state.tableBits allocation.1 hash hashWord objectValue invariant query identity object lookup key
    simpa [sourceSetProbeAddSlots, ite_true] using changeKeys
  | discardMissing lookup =>
    have changeKeys := sourceSetProbeDiscardSlots_membership state.entries state.tableBits allocation.1 hash hashWord objectValue invariant query identity object lookup key
    simpa [sourceSetProbeDiscardSlots, Bool.false_eq_true, ite_false] using changeKeys
  | addStay lookup stay =>
    have changeKeys := sourceSetProbeAddSlots_membership state.entries state.tableBits allocation.1 hash hashWord objectValue invariant query identity object lookup key
    simpa [sourceSetProbeAddSlots, Bool.false_eq_true, ite_false, sourceSetCallAdded, sourceSetArrayWriteState] using changeKeys
  | discardFound lookup =>
    have changeKeys := sourceSetProbeDiscardSlots_membership state.entries state.tableBits allocation.1 hash hashWord objectValue invariant query identity object lookup key
    simpa [sourceSetProbeDiscardSlots, ite_true, sourceSetCallDiscarded, sourceSetArrayWriteState] using changeKeys
  | @addResize state position positions rounds comparisons entries scans slots rehashRounds lookup grow returned resize =>
    have changeKeys := sourceSetProbeAddSlots_membership state.entries state.tableBits allocation.1 hash hashWord objectValue invariant query identity object lookup key
    simp only [sourceSetProbeAddSlots, Bool.false_eq_true, ite_false] at changeKeys
    have permutation := sourceSetResizeRun_keys _ _ hashWord resize
    exact permutation.mem_iff.trans changeKeys

theorem sourceSetStoredCallRun_membership (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat)
    (malloc : Nat → Option Nat) (query : V) (identity : Nat) (objectValue : Nat → V) (object : objectValue identity = query)
    {adding : Bool} {state result : SourceSetStoredState V} {branch : PythonSetMutationBranch} {cost : SourceSetCallCost}
    (run : SourceSetStoredCallRun elementBytes hash hashWord malloc query identity adding state (some branch) result cost)
    (countMatch : SourceSetStoredMatches state) (allocation : SourceSetArrayAllocationValid elementBytes state.array)
    (invariant : SourceSetProbeInvariant state.array.entries state.array.tableBits hash hashWord objectValue) (key : V) :
    key ∈ sourceSetProbeKeys result.array.entries ↔
      if adding then key = query ∨ key ∈ sourceSetProbeKeys state.array.entries else key ∈ sourceSetProbeKeys state.array.entries ∧ key ≠ query :=
  sourceSetMutationCallRun_membership elementBytes hash hashWord malloc query identity objectValue object
    (sourceSetStoredCallRun_project elementBytes hash hashWord malloc query identity run countMatch) allocation invariant key

theorem sourceSetStoredCallRun_error_membership (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat)
    (malloc : Nat → Option Nat) (query : V) (identity : Nat) (objectValue : Nat → V) (object : objectValue identity = query)
    {adding : Bool} {state result : SourceSetStoredState V} {cost : SourceSetCallCost}
    (run : SourceSetStoredCallRun elementBytes hash hashWord malloc query identity adding state none result cost)
    (allocation : SourceSetArrayAllocationValid elementBytes state.array)
    (invariant : SourceSetProbeInvariant state.array.entries state.array.tableBits hash hashWord objectValue) (key : V) :
    key ∈ sourceSetProbeKeys result.array.entries ↔ key = query ∨ key ∈ sourceSetProbeKeys state.array.entries := by
  cases run with
  | addMemoryError lookup grow large failed =>
    have changeKeys := sourceSetProbeAddSlots_membership state.array.entries state.array.tableBits allocation.1 hash hashWord objectValue invariant query identity object lookup key
    simpa [sourceSetProbeAddSlots, Bool.false_eq_true, ite_false, sourceSetStoredAdded, sourceSetCallAdded, sourceSetArrayWriteState] using changeKeys

end LNF.Reducible
