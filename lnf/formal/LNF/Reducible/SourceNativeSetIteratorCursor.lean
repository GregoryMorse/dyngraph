module

public import LNF.Reducible.SourceNativeSetIteratorFrame
import LNF.Reducible.SourceGraphPredRowIterator
import LNF.Reducible.SourceNativeGraphNextFrame

public section

/-! Actual initialized iterator fields supply the stable cursor invariant.
Birth derives it from current set counts; literal yield preserves it for the
physical remaining interval, and exhaustion derives NULL/len zero. This is a
stable client iterator, not arbitrary same-size set mutation or GC semantics. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure NativeSetIteratorCursor (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (iterator object table : Nat)
    (state : SourceSetStoredState V) (fields : NativeSetIteratorFields) (entries : List (PythonSetProbeEntry V)) : Prop where
  words : NativeSetIteratorWords heap iterator fields
  setPointer : fields.setPointer = object
  used : fields.used = state.metadata.used
  ending : fields.position + entries.length = state.array.entries.length
  tableWords : NativeSetKeySuffix heap dummy objectValue table fields.position entries
  lengthHint : fields.lengthHint = (pythonSetKeys (entries.map sourceSetProbeSlot)).length

theorem nativeSetIteratorCursor_born (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (iterator : Nat) (fresh : NativeSetIteratorFresh registry.allocations iterator) :
    NativeSetIteratorCursor (nativeSetIteratorBornRegistry registry iterator object state.metadata.used).heap dummy objectValue iterator object table state
      (nativeSetIteratorInitialFields object state.metadata.used) state.array.entries := by
  have bornReady := nativeSetIteratorBornRegistry_ready dummy objectValue scratch hash registry graph ready iterator object state.metadata.used fresh
  have current := bornReady.receivers.fields object table state present
  have fields := (nativeSetIteratorBornRegistry_fields dummy objectValue scratch registry ready.receivers ready.heap object table state present iterator fresh).2.2
  have counts : state.metadata = sourceSetProbeMetadata state.array.entries := current.countMatch
  have used := congrArg PythonSetMetadata.used counts
  refine ⟨fields, rfl, rfl, by simp [nativeSetIteratorInitialFields], ?_, ?_⟩
  · exact nativeSetTableWords_key_suffix _ bornReady.heap dummy objectValue table state.array.entries current.represented.2.2.2.2.1
  · simpa only [nativeSetIteratorInitialFields, sourceSetProbeMetadata, sourceSetProbeKeys] using used

def nativeSetIteratorAdvancedFields (fields : NativeSetIteratorFields) (pointer : Option Nat) (inspected : Nat) : NativeSetIteratorFields :=
  { fields with
    setPointer := if pointer.isNone then 0 else fields.setPointer
    position := fields.position + inspected + if pointer.isNone then 1 else 0
    lengthHint := if pointer.isNone then fields.lengthHint else fields.lengthHint - 1 }

theorem nativeSetIteratorAdvanceRun_result (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy table slots : Nat) {pointer : Option Nat} {inspected : Nat} {after : NativeWordHeap}
    {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table slots pointer inspected after result events) :
    result = nativeSetIteratorAdvancedFields fields pointer inspected := by
  cases run with
  | exhausted => rfl
  | yielded => simp [nativeSetIteratorAdvancedFields]

omit [DecidableEq V] in
theorem nativeSetIteratorCursor_yield (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object : Nat)
    (fields : NativeSetIteratorFields) (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (table : Nat) (state : SourceSetStoredState V)
    (entries : List (PythonSetProbeEntry V)) (cursor : NativeSetIteratorCursor heap dummy objectValue iterator object table state fields entries)
    (tableOwned : NativeWordOwns allocations (nativeSetTableBuffer table state.array.entries.length))
    (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeSetTableBuffer table state.array.entries.length))
    {pointer : Nat} {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table state.array.entries.length (some pointer)
      (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected after result events)
    (value : (some pointer).map objectValue = (pythonSetNextScan (entries.map sourceSetProbeSlot)).key) :
    NativeSetIteratorCursor after dummy objectValue iterator object table state result (entries.drop (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected) := by
  have fieldsAfter := nativeSetIteratorAdvanceRun_fields allocations heap iterator fields dummy table _ run cursor.words
  have shape := nativeSetIteratorAdvanceRun_result allocations heap iterator fields dummy table _ run
  have found : (pythonSetNextScan (entries.map sourceSetProbeSlot)).key = some (objectValue pointer) := value.symm
  have keys := sourceGraphSetNext_keys (entries.map sourceSetProbeSlot) (objectValue pointer) found
  rw [nativeSetNextScan_remaining_drop] at keys
  have lengths := congrArg List.length keys
  simp only [List.length_cons] at lengths
  obtain ⟨reads, scan, suffix⟩ := nativeSetNextKeyLoop_exists allocations heap dummy dummyPositive objectValue table _ fields.position entries tableOwned cursor.ending cursor.tableWords
  have suffixAfter := nativeSetKeySuffix_frame heap after dummy objectValue table _ _ _ suffix
    (by have ending := nativeSetNextScan_suffix_end entries fields.position _ cursor.ending; omega)
    (nativeSetIteratorAdvanceRun_frame allocations heap iterator fields dummy table _ run _ separate)
  rw [shape] at fieldsAfter ⊢
  simp only [nativeSetIteratorAdvancedFields, Option.isNone_some, Bool.false_eq_true, ite_false, Nat.add_zero] at fieldsAfter ⊢
  refine ⟨fieldsAfter, cursor.setPointer, cursor.used, nativeSetNextScan_suffix_end entries fields.position _ cursor.ending, suffixAfter, ?_⟩
  change fields.lengthHint - 1 = _
  have before := cursor.lengthHint
  omega

omit [DecidableEq V] in
theorem nativeSetIteratorCursor_exhaust (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object : Nat)
    (fields : NativeSetIteratorFields) (dummy : Nat) (objectValue : Nat → V) (table : Nat) (state : SourceSetStoredState V)
    (entries : List (PythonSetProbeEntry V)) (cursor : NativeSetIteratorCursor heap dummy objectValue iterator object table state fields entries)
    {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table state.array.entries.length none
      (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected after result events)
    (value : (none : Option Nat).map objectValue = (pythonSetNextScan (entries.map sourceSetProbeSlot)).key) :
    NativeSetIteratorWords after iterator result ∧ result.setPointer = 0 ∧ result.position = state.array.entries.length + 1 ∧
      result.lengthHint = 0 ∧ result.used = state.metadata.used := by
  have exhausted : (pythonSetNextScan (entries.map sourceSetProbeSlot)).key = none := value.symm
  have complete := pythonSetNextScan_none (entries.map sourceSetProbeSlot) exhausted
  simp only [List.length_map] at complete
  have keys := (pythonSetNextScan_partition (entries.map sourceSetProbeSlot)).2
  rw [exhausted, (pythonSetNextScan_none _ exhausted).1] at keys
  simp only [Option.toList_none, pythonSetKeys, List.filterMap_nil, List.nil_append] at keys
  change pythonSetKeys (entries.map sourceSetProbeSlot) = [] at keys
  have lengthZero : fields.lengthHint = 0 := by rw [cursor.lengthHint, keys]; rfl
  have words := nativeSetIteratorAdvanceRun_fields allocations heap iterator fields dummy table _ run cursor.words
  have shape := nativeSetIteratorAdvanceRun_result allocations heap iterator fields dummy table _ run
  refine ⟨words, ?_, ?_, ?_, ?_⟩
  · rw [shape]; rfl
  · rw [shape]
    change fields.position + (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected + 1 = _
    have ending := cursor.ending
    omega
  · rw [shape]
    exact lengthZero
  · rw [shape]
    exact cursor.used

omit [DecidableEq V] in
theorem nativeSetIteratorCursor_frame (heap after : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (iterator object table : Nat)
    (state : SourceSetStoredState V) (fields : NativeSetIteratorFields) (entries : List (PythonSetProbeEntry V))
    (cursor : NativeSetIteratorCursor heap dummy objectValue iterator object table state fields entries)
    (iteratorFrame : ∀ address, NativeWordMember (nativeSetIteratorBuffer iterator) address → after address = heap address)
    (tableFrame : ∀ address, NativeWordMember (nativeSetTableBuffer table state.array.entries.length) address → after address = heap address) :
    NativeSetIteratorCursor after dummy objectValue iterator object table state fields entries :=
  ⟨nativeSetIteratorWords_frame heap after iterator fields cursor.words iteratorFrame, cursor.setPointer, cursor.used, cursor.ending,
    nativeSetKeySuffix_frame heap after dummy objectValue table _ _ _ cursor.tableWords (by have ending := cursor.ending; omega) tableFrame, cursor.lengthHint⟩

end LNF.Reducible
