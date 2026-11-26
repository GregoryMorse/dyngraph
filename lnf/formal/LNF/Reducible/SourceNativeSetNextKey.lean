module

public import LNF.Reducible.SourceNativeSetEntryReads
import LNF.PythonSetIterator

public section

/-! The pinned setiter_iternext key loop reads current initialized owned words
in increasing slot order. NULL short-circuits the dummy test; dummy has two
key expressions, and an active return has the two tests and final key read.
These count source word expressions, not compiler/machine loads. Iterator
fields, type/refcount/GC/exception and byte/binary implementation stay open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

inductive NativeSetNextKeyLoop (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat)
    (objectValue : Nat → V) (table slots : Nat) : Nat → Option V → List NativeOwnedMemoryEvent → Nat → Prop where
  | exhausted (position : Nat) : slots ≤ position → NativeSetNextKeyLoop allocations heap dummy objectValue table slots position none [] 0
  | null {position : Nat} {key : Option V} {events : List NativeOwnedMemoryEvent} {inspected : Nat} :
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * position) 0 →
      NativeSetNextKeyLoop allocations heap dummy objectValue table slots (position + 1) key events inspected →
      NativeSetNextKeyLoop allocations heap dummy objectValue table slots position key
        (.read (nativeSetTableBuffer table slots) (2 * position) 0 :: events) (inspected + 1)
  | dummy {position : Nat} {key : Option V} {events : List NativeOwnedMemoryEvent} {inspected : Nat} :
      0 < dummy → NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * position) dummy →
      NativeSetNextKeyLoop allocations heap dummy objectValue table slots (position + 1) key events inspected →
      NativeSetNextKeyLoop allocations heap dummy objectValue table slots position key
        (.read (nativeSetTableBuffer table slots) (2 * position) dummy :: .read (nativeSetTableBuffer table slots) (2 * position) dummy :: events) (inspected + 1)
  | active (position pointer : Nat) : 0 < pointer → pointer ≠ dummy →
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * position) pointer →
      NativeSetNextKeyLoop allocations heap dummy objectValue table slots position (some (objectValue pointer))
        [.read (nativeSetTableBuffer table slots) (2 * position) pointer,
          .read (nativeSetTableBuffer table slots) (2 * position) pointer,
          .read (nativeSetTableBuffer table slots) (2 * position) pointer] 1

theorem nativeSetNextKeyLoop_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat)
    (objectValue : Nat → V) (table slots : Nat) {position : Nat} {key : Option V} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetNextKeyLoop allocations heap dummy objectValue table slots position key events inspected) :
    NativeOwnedMemoryRun allocations events heap heap := by
  induction run with
  | exhausted => exact .done heap
  | null read tail ih => exact .next (.read read) ih
  | dummy positive read tail ih => exact .next (.read read) (.next (.read read) ih)
  | active position pointer positive different read => exact .next (.read read) (.next (.read read) (.next (.read read) (.done heap)))

theorem nativeSetNextKeyLoop_read_count (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat)
    (objectValue : Nat → V) (table slots : Nat) {position : Nat} {key : Option V} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetNextKeyLoop allocations heap dummy objectValue table slots position key events inspected) :
    inspected ≤ events.length ∧ events.length ≤ 3 * inspected := by
  induction run with
  | exhausted | active => exact ⟨by simp, by simp⟩
  | null read tail ih => simp only [List.length_cons]; omega
  | dummy positive read tail ih => simp only [List.length_cons]; omega

@[expose] def NativeSetKeySuffix (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (table position : Nat)
    (entries : List (PythonSetProbeEntry V)) : Prop :=
  ∀ index, index < entries.length →
    heap (nativeSetKeyAddress table (position + index)) = some (nativeSetEntryWords dummy (sourceSetProbeArray entries index)).1 ∧
    NativeSetEntryValid dummy objectValue (sourceSetProbeArray entries index)

theorem nativeSetTableWords_key_suffix (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat)
    (objectValue : Nat → V) (table : Nat) (entries : List (PythonSetProbeEntry V))
    (represented : NativeSetTableWords heap dummy objectValue table entries) : NativeSetKeySuffix heap dummy objectValue table 0 entries := by
  intro index inside
  have loaded := represented index inside
  obtain ⟨pointer, cached, key, cache, decoded⟩ := nativeSetLoadEntry_words heap dummy objectValue table index _ loaded
  simp only [Nat.zero_add]
  exact ⟨(nativeSetLoadEntry_exact_words heap heapValid dummy objectValue table index _ loaded).1,
    nativeSetEntryDecode_valid dummy objectValue pointer cached (heapValid _ pointer key) (heapValid _ cached cache) _ decoded⟩

theorem nativeSetKeySuffix_head (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (table position : Nat)
    (entry : PythonSetProbeEntry V) (rest : List (PythonSetProbeEntry V))
    (represented : NativeSetKeySuffix heap dummy objectValue table position (entry :: rest)) :
    heap (nativeSetKeyAddress table position) = some (nativeSetEntryWords dummy entry).1 ∧ NativeSetEntryValid dummy objectValue entry := by
  simpa only [Nat.add_zero, sourceSetProbeArray, List.getElem?_cons_zero, Option.getD_some] using represented 0 (by simp)

theorem nativeSetKeySuffix_tail (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (table position : Nat)
    (entry : PythonSetProbeEntry V) (rest : List (PythonSetProbeEntry V))
    (represented : NativeSetKeySuffix heap dummy objectValue table position (entry :: rest)) :
    NativeSetKeySuffix heap dummy objectValue table (position + 1) rest := by
  intro index inside
  have words := represented (index + 1) (by simp only [List.length_cons]; omega)
  simpa only [sourceSetProbeArray, List.getElem?_cons_succ, Option.getD_some, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using words

theorem nativeSetKeySuffix_frame (heap after : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (table slots position : Nat)
    (entries : List (PythonSetProbeEntry V)) (represented : NativeSetKeySuffix heap dummy objectValue table position entries)
    (bounded : position + entries.length ≤ slots)
    (frame : ∀ address, NativeWordMember (nativeSetTableBuffer table slots) address → after address = heap address) :
    NativeSetKeySuffix after dummy objectValue table position entries := by
  intro index inside
  have words := represented index inside
  exact ⟨(frame _ (nativeSetAddresses_inside table slots (position + index) (by omega)).1).trans words.1, words.2⟩

theorem nativeSetNextKeyLoop_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat) (dummyPositive : 0 < dummy)
    (objectValue : Nat → V) (table slots position : Nat) (entries : List (PythonSetProbeEntry V))
    (owned : NativeWordOwns allocations (nativeSetTableBuffer table slots)) (ending : position + entries.length = slots)
    (represented : NativeSetKeySuffix heap dummy objectValue table position entries) :
    ∃ events,
      NativeSetNextKeyLoop allocations heap dummy objectValue table slots position (pythonSetNextScan (entries.map sourceSetProbeSlot)).key events
        (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected ∧
      NativeSetKeySuffix heap dummy objectValue table (position + (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected)
        (entries.drop (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected) := by
  induction entries generalizing position with
  | nil => exact ⟨[], .exhausted position (by simp at ending; omega), by intro index inside; cases inside⟩
  | cons entry rest ih =>
    have head := nativeSetKeySuffix_head heap dummy objectValue table position entry rest represented
    have tail := nativeSetKeySuffix_tail heap dummy objectValue table position entry rest represented
    have inside : position < slots := by simp only [List.length_cons] at ending; omega
    have read : NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * position) (nativeSetEntryWords dummy entry).1 :=
      ⟨owned, by change 2 * position < 2 * slots; omega, by rw [← nativeSetKeyAddress_word table slots position]; exact head.1⟩
    cases entry with
    | empty =>
      obtain ⟨events, scan, remaining⟩ := ih (position + 1) (by simp only [List.length_cons] at ending; omega) tail
      simp only [List.map_cons, sourceSetProbeSlot, pythonSetNextScan]
      refine ⟨.read (nativeSetTableBuffer table slots) (2 * position) 0 :: events, .null read scan, ?_⟩
      rw [List.drop_succ_cons]
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using remaining
    | dummy =>
      obtain ⟨events, scan, remaining⟩ := ih (position + 1) (by simp only [List.length_cons] at ending; omega) tail
      simp only [List.map_cons, sourceSetProbeSlot, pythonSetNextScan]
      refine ⟨.read (nativeSetTableBuffer table slots) (2 * position) dummy :: .read (nativeSetTableBuffer table slots) (2 * position) dummy :: events,
        .dummy dummyPositive read scan, ?_⟩
      rw [List.drop_succ_cons]
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using remaining
    | active key pointer cached =>
      simp only [List.map_cons, sourceSetProbeSlot, pythonSetNextScan, List.drop_succ_cons, List.drop_zero]
      refine ⟨[.read (nativeSetTableBuffer table slots) (2 * position) pointer,
        .read (nativeSetTableBuffer table slots) (2 * position) pointer,
        .read (nativeSetTableBuffer table slots) (2 * position) pointer], ?_, tail⟩
      rw [← head.2.2.2.2.1]
      exact .active position pointer head.2.1 head.2.2.2.1 read

end LNF.Reducible
