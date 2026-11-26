module

public import LNF.Reducible.SourceNativeSetIteratorCursor

public section

/-! Created, maintained physical cursor fields derive the actual normal next
branch. Exhaustion detaches; a yield retains the remaining physical interval.
No desired next value, completed history or output frame is an input. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeSetIteratorCursor_next_exists (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V)
    (scratch iterator object table : Nat) (state : SourceSetStoredState V)
    (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (ready : NativeSetReceiverReady dummy objectValue object scratch ⟨allocations, heap, table, state⟩)
    (owned : NativeWordOwns allocations (nativeSetIteratorBuffer iterator))
    (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeSetTableBuffer table state.array.entries.length))
    (fields : NativeSetIteratorFields) (entries : List (PythonSetProbeEntry V))
    (cursor : NativeSetIteratorCursor heap dummy objectValue iterator object table state fields entries) :
    ∃ after result events,
      NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state
        (pythonSetNextScan (entries.map sourceSetProbeSlot)).key false after result events
        (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected ∧
      NativeSetIteratorWords after iterator result ∧
      ((pythonSetNextScan (entries.map sourceSetProbeSlot)).key = none →
        result.setPointer = 0 ∧ result.position = state.array.entries.length + 1 ∧ result.lengthHint = 0 ∧ result.used = state.metadata.used) ∧
      (∀ target, (pythonSetNextScan (entries.map sourceSetProbeSlot)).key = some target →
        NativeSetIteratorCursor after dummy objectValue iterator object table state result
          (entries.drop (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected)) := by
  have reads := nativeSetIteratorWords_read allocations heap iterator fields owned cursor.words
  have objectValid := nativeWordOwns_valid allocations ready.allocationsValid _ ready.storage.1
  have attached : fields.setPointer ≠ 0 := by rw [cursor.setPointer]; exact Nat.ne_of_gt objectValid.1
  have usedRead : NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer fields.setPointer) 3 state.metadata.used := by
    rw [cursor.setPointer]
    exact nativeSetStoredWords_read_used allocations heap dummy objectValue object table state ready.represented ready.storage
  have guard : NativeSetIteratorGuardRun allocations heap iterator fields state.metadata.used .proceed heap fields _ :=
    .proceed attached cursor.used reads.1 reads.2.1 usedRead
  have loads : NativeOwnedMemoryRun allocations (nativeSetIteratorScanLoadEvents iterator fields.setPointer table fields state) heap heap := by
    rw [cursor.setPointer]
    exact .next (.read reads.2.2.1)
      (.next (.read (nativeSetStoredWords_read_table allocations heap dummy objectValue object table state ready.represented ready.storage))
        (.next (.read (nativeSetStoredWords_read_mask allocations heap dummy objectValue object table state ready.represented ready.storage)) (.done _)))
  obtain ⟨pointer, after, result, advanceEvents, advance, value, words⟩ := nativeSetIteratorAdvanceRun_exists allocations ready.allocationsValid heap ready.heapValid
    iterator fields owned cursor.words dummy dummyPositive objectValue table state.array.entries.length ready.storage.2.1 separate entries cursor.ending cursor.tableWords cursor.lengthHint
  have run : NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state
      (pointer.map objectValue) false after result _ (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected := .normal guard loads advance
  rw [value] at run
  refine ⟨after, result, _, run, words, ?_, ?_⟩
  · intro exhausted
    cases pointer with
    | some pointer => simp only [Option.map_some, exhausted] at value; cases value
    | none => exact (nativeSetIteratorCursor_exhaust allocations heap iterator object fields dummy objectValue table state entries cursor advance value).2
  · intro target yielded
    cases pointer with
    | none => simp only [Option.map_none, yielded] at value; cases value
    | some pointer => exact nativeSetIteratorCursor_yield allocations heap iterator object fields dummy dummyPositive objectValue table state entries cursor ready.storage.2.1 separate advance value

theorem nativeSetIteratorCreate_cursor_exists (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (malloc : NativeSetRegistry V → Option Nat) (valid : NativeSetIteratorMallocProvenance malloc) :
    ∃ answer after, NativeSetIteratorCreate malloc object state.metadata.used registry answer after ∧
      NativeGraphClientReady dummy objectValue scratch hash after graph ∧
      (∀ iterator, answer = some iterator → NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator) ∧
        NativeSetIteratorProtected scratch after iterator ∧
        NativeSetIteratorCursor after.heap dummy objectValue iterator object table state
          (nativeSetIteratorInitialFields object state.metadata.used) state.array.entries) := by
  cases response : malloc registry with
  | none => exact ⟨none, registry, .error registry response, ready, by intro iterator impossible; cases impossible⟩
  | some iterator =>
    have fresh := valid registry ready.allocations iterator response
    exact ⟨some iterator, _, .created registry iterator response fresh,
      nativeSetIteratorBornRegistry_ready dummy objectValue scratch hash registry graph ready iterator object state.metadata.used fresh,
      by intro observed same; cases same; exact ⟨nativeWordOwns_fresh registry.allocations _,
        nativeSetIteratorBornRegistry_protected dummy objectValue scratch hash registry graph ready iterator object state.metadata.used fresh,
        nativeSetIteratorCursor_born dummy objectValue scratch hash registry graph ready object table state present iterator fresh⟩⟩

end LNF.Reducible
