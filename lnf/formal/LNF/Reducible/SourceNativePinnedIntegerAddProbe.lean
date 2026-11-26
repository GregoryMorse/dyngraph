module

public import LNF.Reducible.SourceNativeIntegerAddCurrent

public section

/-! Literal pinned3.9.25 add scans/rounds. Dummies are skipped, with no extra
read or saved free slot. Termination and the actual terminal unused slot derive
from initial current storage/space; rich return uses the add controls. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

inductive NativePinnedIntegerAddScanRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) : List Nat → Option (Nat × Bool) → List Nat → Nat → List NativeAtomicByteEvent → Prop where
  | done : NativePinnedIntegerAddScanRun allocations heap p entries [] none [] 0 []
  | found (index : Nat) (rest : List Nat) (active : Bool) {comparisons : Nat} {events : List NativeAtomicByteEvent} :
      NativePinnedIntegerAddEntryRun allocations heap p index (sourceSetProbeArray entries index) (some active) comparisons events →
      NativePinnedIntegerAddScanRun allocations heap p entries (index :: rest) (some (index, active)) [index] comparisons events
  | next (index : Nat) (rest : List Nat) {answer : Option (Nat × Bool)} {positions : List Nat} {entryComparisons comparisons : Nat}
      {entryEvents events : List NativeAtomicByteEvent} :
      NativePinnedIntegerAddEntryRun allocations heap p index (sourceSetProbeArray entries index) none entryComparisons entryEvents →
      NativePinnedIntegerAddScanRun allocations heap p entries rest answer positions comparisons events →
      NativePinnedIntegerAddScanRun allocations heap p entries (index :: rest) answer (index :: positions) (entryComparisons + comparisons) (entryEvents ++ events)

theorem nativePinnedIntegerAddScanRun_spec (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) {window positions : List Nat} {answer : Option (Nat × Bool)} {comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativePinnedIntegerAddScanRun allocations heap p entries window answer positions comparisons events) :
    (answer, positions, comparisons) = pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window := by
  induction run with
  | done => rfl
  | found index rest active entryRun =>
    have test := nativePinnedIntegerAddEntryRun_spec allocations heap p index entryRun
    have result : (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).1 = some active := (congrArg Prod.fst test).symm
    have count : (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).2 = _ := (congrArg Prod.snd test).symm
    simp only [pythonSetProbeScan, result, count]
  | next index rest entryRun tail ih =>
    have test := nativePinnedIntegerAddEntryRun_spec allocations heap p index entryRun
    have result : (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).1 = none := (congrArg Prod.fst test).symm
    simp only [pythonSetProbeScan, result]
    have count := congrArg Prod.snd test
    have answerSame := congrArg Prod.fst ih
    have positionSame := congrArg (fun value => value.2.1) ih
    have comparisonSame := congrArg (fun value => value.2.2) ih
    simp only [Prod.fst, Prod.snd] at count answerSame positionSame comparisonSame
    rw [← count, ← answerSame, ← positionSame, ← comparisonSame]

theorem nativePinnedIntegerAddScanRun_memory (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    {window positions : List Nat} {answer : Option (Nat × Bool)} {comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativePinnedIntegerAddScanRun allocations heap p entries window answer positions comparisons events) :
    NativeAtomicByteRun allocations heap events allocations heap ∧ events.length ≤ nativeIntegerProbePositionsWeight p entries positions := by
  induction run with
  | done => exact ⟨.done allocations heap, Nat.le_refl 0⟩
  | found index rest active entryRun =>
    have actual := nativePinnedIntegerAddEntryRun_memory allocations valid heap p index entryRun
    exact ⟨actual.1, by simpa only [nativeIntegerProbePositionsWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using actual.2⟩
  | next index rest entryRun tail ih =>
    have actual := nativePinnedIntegerAddEntryRun_memory allocations valid heap p index entryRun
    exact ⟨nativeAtomicByteRun_append actual.1 ih.1, by
      simp only [List.length_append, nativeIntegerProbePositionsWeight, List.map_cons, List.sum_cons] at *; omega⟩

theorem nativePinnedIntegerAddScanRun_build (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerAddCurrentFields allocations heap p entries) (window : List Nat) (inside : ∀ index, index ∈ window → index < entries.length) :
    ∃ answer positions comparisons events, NativePinnedIntegerAddScanRun allocations heap p entries window answer positions comparisons events := by
  induction window with
  | nil => exact ⟨none, [], 0, [], .done⟩
  | cons index rest ih =>
    obtain ⟨entryEvents, entryRun⟩ := nativeIntegerAddCurrentFields_entry_exists allocations valid heap heapValid p entries fields index (inside index List.mem_cons_self)
    cases result : (pythonSetProbeTest (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (sourceSetProbeArray entries index)).1 with
    | some active =>
      rw [result] at entryRun
      exact ⟨some (index, active), [index], _, entryEvents, .found index rest active entryRun⟩
    | none =>
      rw [result] at entryRun
      obtain ⟨answer, positions, comparisons, events, tail⟩ := ih (by intro other present; exact inside other (List.mem_cons_of_mem index present))
      exact ⟨answer, index :: positions, _, entryEvents ++ events, .next index rest entryRun tail⟩

theorem nativePinnedIntegerAddScanRun_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerAddCurrentFields allocations heap p entries) (window : List Nat) (inside : ∀ index, index ∈ window → index < entries.length) :
    ∃ events, NativePinnedIntegerAddScanRun allocations heap p entries window
      (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).1
      (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).2.1
      (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).2.2 events := by
  obtain ⟨answer, positions, comparisons, events, actual⟩ := nativePinnedIntegerAddScanRun_build allocations valid heap heapValid p entries fields window inside
  have same := nativePinnedIntegerAddScanRun_spec allocations heap p entries actual
  have answerSame : answer = (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).1 := congrArg Prod.fst same
  have positionSame : positions = (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).2.1 := congrArg (fun value => value.2.1) same
  have comparisonSame : comparisons = (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash window).2.2 := congrArg (fun value => value.2.2) same
  rw [answerSame, positionSame, comparisonSame] at actual
  exact ⟨events, actual⟩
inductive NativePinnedIntegerAddRoundsRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) : PythonSetProbeState → Nat × Bool → List Nat → Nat → Nat → List NativeAtomicByteEvent → Prop where
  | found {state : PythonSetProbeState} {answer : Nat × Bool} {events : List NativeAtomicByteEvent} :
      NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 5 p.table →
      NativePinnedIntegerAddScanRun allocations heap p entries (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).1
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.2 events →
      (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).1 = some answer →
      NativePinnedIntegerAddRoundsRun allocations heap p entries state answer
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1 1
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.2
        (nativeIntegerProbeHeaderEvent p 5 p.table :: events)
  | next {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events tailEvents : List NativeAtomicByteEvent} :
      NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 5 p.table →
      NativePinnedIntegerAddScanRun allocations heap p entries (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).1
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.2 events →
      (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).1 = none →
      NativePinnedIntegerAddRoundsRun allocations heap p entries (pythonSetProbeAdvance 64 p.tableBits state) answer positions rounds comparisons tailEvents →
      NativePinnedIntegerAddRoundsRun allocations heap p entries state answer
        ((pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1 ++ positions)
        (rounds + 1) ((pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.2 + comparisons)
        (nativeIntegerProbeHeaderEvent p 5 p.table :: (events ++ tailEvents))

theorem nativePinnedIntegerAddRoundsRun_spec (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativePinnedIntegerAddRoundsRun allocations heap p entries state answer positions rounds comparisons events) :
    PythonSetProbeRun (sourceSetProbeArray entries) 64 p.tableBits (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash state answer positions rounds comparisons := by
  induction run with
  | found tableRead scan hit => exact .found hit
  | next tableRead scan missing tail ih => exact .next missing ih

theorem nativePinnedIntegerAddRoundsRun_memory (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativePinnedIntegerAddRoundsRun allocations heap p entries state answer positions rounds comparisons events) :
    NativeAtomicByteRun allocations heap events allocations heap ∧ events.length ≤ rounds + nativeIntegerProbePositionsWeight p entries positions := by
  induction run with
  | found tableRead scan hit =>
    have actual := nativePinnedIntegerAddScanRun_memory allocations valid heap p entries scan
    exact ⟨.next (nativeIntegerProbeHeaderEvent_step allocations valid heap p 5 p.table tableRead) actual.1, by simp only [List.length_cons]; omega⟩
  | next tableRead scan missing tail ih =>
    have actual := nativePinnedIntegerAddScanRun_memory allocations valid heap p entries scan
    exact ⟨.next (nativeIntegerProbeHeaderEvent_step allocations valid heap p 5 p.table tableRead) (nativeAtomicByteRun_append actual.1 ih.1), by
      simp only [List.length_cons, List.length_append, nativeIntegerProbePositionsWeight_append]; omega⟩

theorem nativePinnedIntegerAddRoundsRun_of_probe (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerAddCurrentFields allocations heap p entries)
    {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 p.tableBits (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash state answer positions rounds comparisons)
    (inside : state.index < nativeIntegerProbeCapacity p) :
    ∃ events, NativePinnedIntegerAddRoundsRun allocations heap p entries state answer positions rounds comparisons events := by
  induction run with
  | @found state answer hit =>
    obtain ⟨events, scan⟩ := nativePinnedIntegerAddScanRun_exists allocations valid heap heapValid p entries fields (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)
      (by intro index present; rw [fields.capacity]; exact pythonSetProbeWindow_indices _ _ inside index present)
    exact ⟨_, .found fields.common.tableRead scan hit⟩
  | @next state answer positions rounds comparisons missing tail ih =>
    obtain ⟨events, scan⟩ := nativePinnedIntegerAddScanRun_exists allocations valid heap heapValid p entries fields (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)
      (by intro index present; rw [fields.capacity]; exact pythonSetProbeWindow_indices _ _ inside index present)
    obtain ⟨tailEvents, actualTail⟩ := ih (pythonSetProbeAdvance_inside 64 p.tableBits state)
    exact ⟨_, .next fields.common.tableRead scan missing actualTail⟩

inductive NativePinnedIntegerAddProbeRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) : Nat × Bool → List Nat → Nat → Nat → List NativeAtomicByteEvent → Prop where
  | begin {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent} :
      NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 4 (nativeIntegerProbeMask p) →
      NativePinnedIntegerAddRoundsRun allocations heap p entries (pythonSetProbeInitial p.tableBits (nativeIntegerProbeHashWord p)) answer positions rounds comparisons events →
      NativePinnedIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons (nativeIntegerProbeHeaderEvent p 4 (nativeIntegerProbeMask p) :: events)

theorem nativePinnedIntegerAddProbeRun_spec (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativePinnedIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons events) :
    PythonSetProbeRun (sourceSetProbeArray entries) 64 p.tableBits (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash
      (pythonSetProbeInitial p.tableBits (nativeIntegerProbeHashWord p)) answer positions rounds comparisons := by
  cases run with
  | begin maskRead actual => exact nativePinnedIntegerAddRoundsRun_spec allocations heap p entries actual

theorem nativePinnedIntegerAddProbeRun_memory (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativePinnedIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons events) :
    NativeAtomicByteRun allocations heap events allocations heap ∧ events.length ≤ 1 + rounds + nativeIntegerProbePositionsWeight p entries positions := by
  cases run with
  | begin maskRead actual =>
    have memory := nativePinnedIntegerAddRoundsRun_memory allocations valid heap p entries actual
    exact ⟨.next (nativeIntegerProbeHeaderEvent_step allocations valid heap p 4 (nativeIntegerProbeMask p) maskRead) memory.1, by simp only [List.length_cons]; omega⟩

theorem nativePinnedIntegerAddProbeRun_bounded (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (fields : NativeIntegerAddCurrentFields allocations heap p entries) (signed : p.tableBits ≤ 63)
    (space : pythonSetFilledSlots (entries.map sourceSetProbeSlot) < entries.length)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativePinnedIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons events) :
    rounds ≤ 13 + entries.length ∧ positions.length ≤ 10 * (13 + entries.length) ∧ comparisons ≤ positions.length ∧
      ∀ position, position ∈ positions → position < entries.length ∧ position + 9 < 2 ^ 64 := by
  exact sourceSetProbeArray_lookup_bounded entries p.tableBits signed fields.capacity space (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash
    (nativeIntegerProbeHashWord p) (nativeSigned64Encode_bound p.hash fields.common.hashValid) (nativePinnedIntegerAddProbeRun_spec allocations heap p entries run)

theorem nativePinnedIntegerAddProbeRun_native (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (fields : NativeIntegerAddCurrentFields allocations heap p entries)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativePinnedIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons events) :
    PythonSetProbeRun (nativeSetProbeArray (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.table) 64 p.tableBits
      (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeInitial p.tableBits (nativeIntegerProbeHashWord p)) answer positions rounds comparisons :=
  nativeSetProbeRun_lift (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.table entries fields.represented p.tableBits fields.capacity
    (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (nativeIntegerProbeHashWord p) (nativePinnedIntegerAddProbeRun_spec allocations heap p entries run)

theorem nativePinnedIntegerAddProbeRun_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerAddCurrentFields allocations heap p entries) (signed : p.tableBits ≤ 63)
    (space : pythonSetFilledSlots (entries.map sourceSetProbeSlot) < entries.length) :
    ∃ answer positions rounds comparisons events,
      NativePinnedIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons events ∧
      NativeAtomicByteRun allocations heap events allocations heap ∧
      events.length ≤ 1 + rounds + nativeIntegerProbePositionsWeight p entries positions ∧
      rounds ≤ 13 + entries.length ∧ positions.length ≤ 10 * (13 + entries.length) ∧ comparisons ≤ positions.length ∧
      ∀ position, position ∈ positions → position < entries.length ∧ position + 9 < 2 ^ 64 := by
  obtain ⟨answer, positions, rounds, comparisons, logical, bound⟩ := sourceSetProbeArray_lookup_exists entries p.tableBits signed fields.capacity space
    (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (nativeIntegerProbeHashWord p) (nativeSigned64Encode_bound p.hash fields.common.hashValid)
  obtain ⟨events, actualRounds⟩ := nativePinnedIntegerAddRoundsRun_of_probe allocations valid heap heapValid p entries fields logical (pythonSetProbeInitial_inside p.tableBits (nativeIntegerProbeHashWord p))
  have actual := NativePinnedIntegerAddProbeRun.begin fields.common.maskRead actualRounds
  have memory := nativePinnedIntegerAddProbeRun_memory allocations valid heap p entries actual
  exact ⟨answer, positions, rounds, comparisons, _, actual, memory.1, memory.2, bound⟩

end LNF.Reducible
