module

public import LNF.Reducible.SourceNativeIntegerProbeEntry
import LNF.Reducible.SourceNativeSetProbe

public section

/-! SAME actual partial linear probe scans, using byte-decoded integer
equality and ordered entry episodes. Initial owned table/objects construct
all visited entries; a completed scan/prefix/comparator/return/cost is not
an existence input. Ghost list reads are indexed views, not list execution. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerProbeTableFields (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) : Prop where
  common : NativeIntegerProbeCommonFields allocations heap p
  capacity : entries.length = nativeIntegerProbeCapacity p
  tableOwned : NativeWordOwns allocations (nativeSetTableBuffer p.table entries.length)
  represented : NativeSetTableWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.table entries
  keys : ∀ index, index < entries.length → ∀ value pointer hash,
    sourceSetProbeArray entries index = .active value pointer hash → NativeIntegerProbeKeyFields allocations heap p pointer

theorem nativeIntegerProbeTableFields_entry_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerProbeTableFields allocations heap p entries) (index : Nat) (inside : index < entries.length) :
    ∃ events, NativeIntegerProbeEntryRun allocations heap p index (sourceSetProbeArray entries index)
      (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).1
      (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).2 events := by
  obtain ⟨pointer, cached, keyRead, hashRead, decoded⟩ := nativeSetTableWords_read_entry allocations (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.table entries fields.represented fields.tableOwned index inside
  rw [fields.capacity] at keyRead hashRead
  exact nativeIntegerProbeEntryRun_exists allocations valid heap heapValid p index pointer cached _ fields.common keyRead hashRead decoded (fields.keys index inside)

@[expose] def nativeIntegerProbePositionsWeight (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (positions : List Nat) : Nat :=
  ((positions.map (fun index => nativeIntegerProbeEntryWeight p (sourceSetProbeArray entries index))).sum)

inductive NativeIntegerProbeScanRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) : List Nat → Option (Nat × Bool) → List Nat → Nat → List NativeAtomicByteEvent → Prop where
  | done : NativeIntegerProbeScanRun allocations heap p entries [] none [] 0 []
  | found (index : Nat) (rest : List Nat) (active : Bool) {comparisons : Nat} {events : List NativeAtomicByteEvent} :
      NativeIntegerProbeEntryRun allocations heap p index (sourceSetProbeArray entries index) (some active) comparisons events →
      NativeIntegerProbeScanRun allocations heap p entries (index :: rest) (some (index, active)) [index] comparisons events
  | next (index : Nat) (rest : List Nat) {answer : Option (Nat × Bool)} {positions : List Nat} {entryComparisons comparisons : Nat}
      {entryEvents events : List NativeAtomicByteEvent} :
      NativeIntegerProbeEntryRun allocations heap p index (sourceSetProbeArray entries index) none entryComparisons entryEvents →
      NativeIntegerProbeScanRun allocations heap p entries rest answer positions comparisons events →
      NativeIntegerProbeScanRun allocations heap p entries (index :: rest) answer (index :: positions) (entryComparisons + comparisons) (entryEvents ++ events)

theorem nativeIntegerProbeScanRun_spec (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) {window positions : List Nat} {answer : Option (Nat × Bool)} {comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerProbeScanRun allocations heap p entries window answer positions comparisons events) :
    (answer, positions, comparisons) = pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window := by
  induction run with
  | done => rfl
  | found index rest active entryRun =>
    have test := nativeIntegerProbeEntryRun_spec allocations heap p index entryRun
    have result : (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).1 = some active := (congrArg Prod.fst test).symm
    have count : (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).2 = _ := (congrArg Prod.snd test).symm
    simp only [pythonSetProbeScan, result, count]
  | next index rest entryRun tail ih =>
    have test := nativeIntegerProbeEntryRun_spec allocations heap p index entryRun
    have result : (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).1 = none := (congrArg Prod.fst test).symm
    simp only [pythonSetProbeScan, result]
    have count := congrArg Prod.snd test
    have answerSame := congrArg Prod.fst ih
    have positionSame := congrArg (fun value => value.2.1) ih
    have comparisonSame := congrArg (fun value => value.2.2) ih
    simp only [Prod.fst, Prod.snd] at count answerSame positionSame comparisonSame
    rw [← count, ← answerSame, ← positionSame, ← comparisonSame]

theorem nativeIntegerProbeScanRun_memory (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    {window positions : List Nat} {answer : Option (Nat × Bool)} {comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerProbeScanRun allocations heap p entries window answer positions comparisons events) :
    NativeAtomicByteRun allocations heap events allocations heap ∧ events.length ≤ nativeIntegerProbePositionsWeight p entries positions := by
  induction run with
  | done => exact ⟨.done allocations heap, Nat.le_refl 0⟩
  | found index rest active entryRun =>
    have actual := nativeIntegerProbeEntryRun_memory allocations valid heap p index entryRun
    exact ⟨actual.1, by simpa only [nativeIntegerProbePositionsWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using actual.2⟩
  | next index rest entryRun tail ih =>
    have actual := nativeIntegerProbeEntryRun_memory allocations valid heap p index entryRun
    exact ⟨nativeAtomicByteRun_append actual.1 ih.1, by
      simp only [List.length_append, nativeIntegerProbePositionsWeight, List.map_cons, List.sum_cons] at *; omega⟩

theorem nativeIntegerProbeScanRun_build (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerProbeTableFields allocations heap p entries) (window : List Nat) (inside : ∀ index, index ∈ window → index < entries.length) :
    ∃ answer positions comparisons events, NativeIntegerProbeScanRun allocations heap p entries window answer positions comparisons events := by
  induction window with
  | nil => exact ⟨none, [], 0, [], .done⟩
  | cons index rest ih =>
    obtain ⟨entryEvents, entryRun⟩ := nativeIntegerProbeTableFields_entry_exists allocations valid heap heapValid p entries fields index (inside index List.mem_cons_self)
    cases result : (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).1 with
    | some active =>
      rw [result] at entryRun
      exact ⟨some (index, active), [index], _, entryEvents, .found index rest active entryRun⟩
    | none =>
      rw [result] at entryRun
      obtain ⟨answer, positions, comparisons, events, tail⟩ := ih (by intro other present; exact inside other (List.mem_cons_of_mem index present))
      exact ⟨answer, index :: positions, _, entryEvents ++ events, .next index rest entryRun tail⟩

theorem nativeIntegerProbeScanRun_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerProbeTableFields allocations heap p entries) (window : List Nat) (inside : ∀ index, index ∈ window → index < entries.length) :
    ∃ events, NativeIntegerProbeScanRun allocations heap p entries window
      (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).1
      (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).2.1
      (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).2.2 events := by
  obtain ⟨answer, positions, comparisons, events, actual⟩ := nativeIntegerProbeScanRun_build allocations valid heap heapValid p entries fields window inside
  have same := nativeIntegerProbeScanRun_spec allocations heap p entries actual
  have answerSame : answer = (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).1 := congrArg Prod.fst same
  have positionSame : positions = (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).2.1 := congrArg (fun value => value.2.1) same
  have comparisonSame : comparisons = (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).2.2 := congrArg (fun value => value.2.2) same
  rw [answerSame, positionSame, comparisonSame] at actual
  exact ⟨events, actual⟩

end LNF.Reducible
