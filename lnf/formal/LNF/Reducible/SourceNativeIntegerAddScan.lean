module

public import LNF.Reducible.SourceNativeIntegerAddEntry

public section

/-! SAME add-specific partial scans carry the last encountered dummy slot.
The executed extra cached-hash reads determine dummy selection; matched
rich episodes use adding controls. Ghost positions preserve the physical
partial scan, and their recurrence determines the local freeslot register. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerAddTableFields_entry_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerProbeTableFields allocations heap p entries) (index : Nat) (inside : index < entries.length) :
    ∃ events, NativeIntegerAddEntryRun allocations heap p index (sourceSetProbeArray entries index)
      (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).1
      (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).2 events := by
  obtain ⟨pointer, cached, keyRead, hashRead, decoded⟩ := nativeSetTableWords_read_entry allocations (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.table entries fields.represented fields.tableOwned index inside
  rw [fields.capacity] at keyRead hashRead
  exact nativeIntegerAddEntryRun_exists allocations valid heap heapValid p index pointer cached _ fields.common keyRead hashRead decoded (fields.keys index inside)

@[expose] def nativeIntegerAddRemember (entry : PythonSetProbeEntry Int) (index : Nat) (free : Option Nat) : Option Nat :=
  match entry with
  | .dummy => some index
  | _ => free

@[expose] def nativeIntegerAddFreeSlots (entries : List (PythonSetProbeEntry Int)) : List Nat → Option Nat → Option Nat
  | [], free => free
  | index :: rest, free => nativeIntegerAddFreeSlots entries rest (nativeIntegerAddRemember (sourceSetProbeArray entries index) index free)

theorem nativeIntegerAddRemember_not_dummy (entry : PythonSetProbeEntry Int) (index : Nat) (free : Option Nat) (notDummy : entry ≠ .dummy) :
    nativeIntegerAddRemember entry index free = free := by
  cases entry with
  | empty | active => rfl
  | dummy => exact False.elim (notDummy rfl)

theorem nativeIntegerAddRemember_found (query : Int) (identity : Nat) (hash : Int) (entry : PythonSetProbeEntry Int) (active : Bool)
    (found : (pythonSetProbeTest query identity hash entry).1 = some active) (index : Nat) (free : Option Nat) :
    nativeIntegerAddRemember entry index free = free := by
  cases entry with
  | empty | active => rfl
  | dummy => cases found

theorem nativeIntegerAddFreeSlots_append (entries : List (PythonSetProbeEntry Int)) (left right : List Nat) (free : Option Nat) :
    nativeIntegerAddFreeSlots entries (left ++ right) free = nativeIntegerAddFreeSlots entries right (nativeIntegerAddFreeSlots entries left free) := by
  induction left generalizing free with
  | nil => rfl
  | cons index rest ih => exact ih _

theorem nativeIntegerAddFreeSlots_last (entries : List (PythonSetProbeEntry Int)) (positions : List Nat) (free : Option Nat) :
    (nativeIntegerAddFreeSlots entries positions free = free ∧ ∀ index, index ∈ positions → sourceSetProbeArray entries index ≠ .dummy) ∨
      ∃ before index after, nativeIntegerAddFreeSlots entries positions free = some index ∧ positions = before ++ index :: after ∧
        sourceSetProbeArray entries index = .dummy ∧ ∀ later, later ∈ after → sourceSetProbeArray entries later ≠ .dummy := by
  classical
  induction positions generalizing free with
  | nil => exact Or.inl ⟨rfl, by intro index present; cases present⟩
  | cons index rest ih =>
    have tail := ih (nativeIntegerAddRemember (sourceSetProbeArray entries index) index free)
    rcases tail with ⟨same, clean⟩ | ⟨before, last, after, same, split, dummy, clean⟩
    · by_cases dummy : sourceSetProbeArray entries index = .dummy
      · exact Or.inr ⟨[], index, rest, by simpa only [nativeIntegerAddFreeSlots, dummy, nativeIntegerAddRemember] using same, rfl, dummy, clean⟩
      · refine Or.inl ⟨?_, ?_⟩
        · simpa only [nativeIntegerAddFreeSlots, nativeIntegerAddRemember_not_dummy _ index free dummy] using same
        · intro later present; rcases List.mem_cons.mp present with sameIndex | inTail
          · exact sameIndex ▸ dummy
          · exact clean later inTail
    · exact Or.inr ⟨index :: before, last, after, same, by simpa only [List.cons_append] using congrArg (List.cons index) split, dummy, clean⟩

inductive NativeIntegerAddScanRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) : Option Nat → List Nat → Option (Nat × Bool) → List Nat → Nat → Option Nat → List NativeAtomicByteEvent → Prop where
  | done (free : Option Nat) : NativeIntegerAddScanRun allocations heap p entries free [] none [] 0 free []
  | found (index : Nat) (rest : List Nat) (active : Bool) (free : Option Nat) {comparisons : Nat} {events : List NativeAtomicByteEvent} :
      NativeIntegerAddEntryRun allocations heap p index (sourceSetProbeArray entries index) (some active) comparisons events →
      NativeIntegerAddScanRun allocations heap p entries free (index :: rest) (some (index, active)) [index] comparisons free events
  | next (index : Nat) (rest : List Nat) (free : Option Nat) {answer : Option (Nat × Bool)} {positions : List Nat} {entryComparisons comparisons : Nat}
      {resultFree : Option Nat} {entryEvents events : List NativeAtomicByteEvent} :
      NativeIntegerAddEntryRun allocations heap p index (sourceSetProbeArray entries index) none entryComparisons entryEvents →
      NativeIntegerAddScanRun allocations heap p entries (nativeIntegerAddRemember (sourceSetProbeArray entries index) index free) rest answer positions comparisons resultFree events →
      NativeIntegerAddScanRun allocations heap p entries free (index :: rest) answer (index :: positions) (entryComparisons + comparisons) resultFree (entryEvents ++ events)

theorem nativeIntegerAddScanRun_spec (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) {free resultFree : Option Nat} {window positions : List Nat} {answer : Option (Nat × Bool)} {comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddScanRun allocations heap p entries free window answer positions comparisons resultFree events) :
    (answer, positions, comparisons) = pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window := by
  induction run with
  | done free => rfl
  | found index rest active free entryRun =>
    have test := nativeIntegerAddEntryRun_spec allocations heap p index entryRun
    have result : (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).1 = some active := (congrArg Prod.fst test).symm
    have count : (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).2 = _ := (congrArg Prod.snd test).symm
    simp only [pythonSetProbeScan, result, count]
  | next index rest free entryRun tail ih =>
    have test := nativeIntegerAddEntryRun_spec allocations heap p index entryRun
    have result : (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).1 = none := (congrArg Prod.fst test).symm
    simp only [pythonSetProbeScan, result]
    have count := congrArg Prod.snd test
    have answerSame := congrArg Prod.fst ih
    have positionSame := congrArg (fun value => value.2.1) ih
    have comparisonSame := congrArg (fun value => value.2.2) ih
    simp only [Prod.fst, Prod.snd] at count answerSame positionSame comparisonSame
    rw [← count, ← answerSame, ← positionSame, ← comparisonSame]

theorem nativeIntegerAddScanRun_memory (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    {free resultFree : Option Nat} {window positions : List Nat} {answer : Option (Nat × Bool)} {comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddScanRun allocations heap p entries free window answer positions comparisons resultFree events) :
    NativeAtomicByteRun allocations heap events allocations heap ∧ events.length ≤ nativeIntegerProbePositionsWeight p entries positions := by
  induction run with
  | done free => exact ⟨.done allocations heap, Nat.le_refl 0⟩
  | found index rest active free entryRun =>
    have actual := nativeIntegerAddEntryRun_memory allocations valid heap p index entryRun
    exact ⟨actual.1, by simpa only [nativeIntegerProbePositionsWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using actual.2⟩
  | next index rest free entryRun tail ih =>
    have actual := nativeIntegerAddEntryRun_memory allocations valid heap p index entryRun
    exact ⟨nativeAtomicByteRun_append actual.1 ih.1, by
      simp only [List.length_append, nativeIntegerProbePositionsWeight, List.map_cons, List.sum_cons] at *; omega⟩

theorem nativeIntegerAddScanRun_freeslot (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) {free resultFree : Option Nat} {window positions : List Nat} {answer : Option (Nat × Bool)} {comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddScanRun allocations heap p entries free window answer positions comparisons resultFree events) :
    resultFree = nativeIntegerAddFreeSlots entries positions free := by
  induction run with
  | done free => rfl
  | found index rest active free entryRun =>
    have test := nativeIntegerAddEntryRun_spec allocations heap p index entryRun
    have hit : (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).1 = some active := (congrArg Prod.fst test).symm
    exact (nativeIntegerAddRemember_found _ _ _ _ active hit index free).symm
  | next index rest free entryRun tail ih => exact ih

theorem nativeIntegerAddScanRun_build (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerProbeTableFields allocations heap p entries) (window : List Nat) (inside : ∀ index, index ∈ window → index < entries.length) (free : Option Nat) :
    ∃ answer positions comparisons resultFree events, NativeIntegerAddScanRun allocations heap p entries free window answer positions comparisons resultFree events := by
  induction window generalizing free with
  | nil => exact ⟨none, [], 0, free, [], .done free⟩
  | cons index rest ih =>
    obtain ⟨entryEvents, entryRun⟩ := nativeIntegerAddTableFields_entry_exists allocations valid heap heapValid p entries fields index (inside index List.mem_cons_self)
    cases result : (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).1 with
    | some active =>
      rw [result] at entryRun
      exact ⟨some (index, active), [index], _, free, entryEvents, .found index rest active free entryRun⟩
    | none =>
      rw [result] at entryRun
      obtain ⟨answer, positions, comparisons, resultFree, events, tail⟩ := ih (by intro other present; exact inside other (List.mem_cons_of_mem index present)) (nativeIntegerAddRemember (sourceSetProbeArray entries index) index free)
      exact ⟨answer, index :: positions, _, resultFree, entryEvents ++ events, .next index rest free entryRun tail⟩

theorem nativeIntegerAddScanRun_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerProbeTableFields allocations heap p entries) (window : List Nat) (inside : ∀ index, index ∈ window → index < entries.length) (free : Option Nat) :
    ∃ events, NativeIntegerAddScanRun allocations heap p entries free window
      (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).1
      (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).2.1
      (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).2.2
      (nativeIntegerAddFreeSlots entries (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).2.1 free) events := by
  obtain ⟨answer, positions, comparisons, resultFree, events, actual⟩ := nativeIntegerAddScanRun_build allocations valid heap heapValid p entries fields window inside free
  have same := nativeIntegerAddScanRun_spec allocations heap p entries actual
  have freeSame := nativeIntegerAddScanRun_freeslot allocations heap p entries actual
  have answerSame : answer = (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).1 := congrArg Prod.fst same
  have positionSame : positions = (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).2.1 := congrArg (fun value => value.2.1) same
  have comparisonSame : comparisons = (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).2.2 := congrArg (fun value => value.2.2) same
  rw [freeSame, answerSame, positionSame, comparisonSame] at actual
  exact ⟨events, actual⟩

end LNF.Reducible
