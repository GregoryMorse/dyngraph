module

public import LNF.Reducible.SourceNativeIntegerProbeScan

public section

/-! Normal frozen integer set_lookkey: actual initial mask and per-round
table-pointer reads, SAME ordered partial scans, and literal wrapped probe
advance. Ordinary initialized storage and unused space construct termination
internally. The payload bound charges only visited entries, retaining integer
digit lengths. Query hashing, add/freeslot, general callbacks, ABI/backend and
machine arithmetic/control cost remain separate obligations. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeIntegerProbeHeaderEvent (p : NativeIntegerProbeParameters) (index value : Nat) : NativeAtomicByteEvent :=
  .lifetime (.memory (nativeWordMemoryEventBytes (.read (nativeSetHeaderBuffer p.object) index value)))

theorem nativeIntegerProbeHeaderEvent_step (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (index value : Nat)
    (read : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) index value) :
    NativeAtomicByteStep allocations heap (nativeIntegerProbeHeaderEvent p index value) allocations heap := by
  exact .lifetime (.memory (.scalar (.read (nativeOwnedWordRead_byte allocations valid heap _ _ _ read))))

theorem nativeIntegerProbePositionsWeight_append (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (left right : List Nat) :
    nativeIntegerProbePositionsWeight p entries (left ++ right) = nativeIntegerProbePositionsWeight p entries left + nativeIntegerProbePositionsWeight p entries right := by
  simp only [nativeIntegerProbePositionsWeight, List.map_append, List.sum_append]

inductive NativeIntegerProbeRoundsRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) : PythonSetProbeState → Nat × Bool → List Nat → Nat → Nat → List NativeAtomicByteEvent → Prop where
  | found {state : PythonSetProbeState} {answer : Nat × Bool} {events : List NativeAtomicByteEvent} :
      NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 5 p.table →
      NativeIntegerProbeScanRun allocations heap p entries (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).1
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.2 events →
      (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).1 = some answer →
      NativeIntegerProbeRoundsRun allocations heap p entries state answer
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1 1
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.2
        (nativeIntegerProbeHeaderEvent p 5 p.table :: events)
  | next {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events tailEvents : List NativeAtomicByteEvent} :
      NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 5 p.table →
      NativeIntegerProbeScanRun allocations heap p entries (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).1
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.2 events →
      (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).1 = none →
      NativeIntegerProbeRoundsRun allocations heap p entries (pythonSetProbeAdvance 64 p.tableBits state) answer positions rounds comparisons tailEvents →
      NativeIntegerProbeRoundsRun allocations heap p entries state answer
        ((pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1 ++ positions)
        (rounds + 1) ((pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.2 + comparisons)
        (nativeIntegerProbeHeaderEvent p 5 p.table :: (events ++ tailEvents))

theorem nativeIntegerProbeRoundsRun_spec (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerProbeRoundsRun allocations heap p entries state answer positions rounds comparisons events) :
    PythonSetProbeRun (sourceSetProbeArray entries) 64 p.tableBits (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash state answer positions rounds comparisons := by
  induction run with
  | found tableRead scan hit => exact .found hit
  | next tableRead scan missing tail ih => exact .next missing ih

theorem nativeIntegerProbeRoundsRun_memory (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerProbeRoundsRun allocations heap p entries state answer positions rounds comparisons events) :
    NativeAtomicByteRun allocations heap events allocations heap ∧ events.length ≤ rounds + nativeIntegerProbePositionsWeight p entries positions := by
  induction run with
  | found tableRead scan hit =>
    have actual := nativeIntegerProbeScanRun_memory allocations valid heap p entries scan
    exact ⟨.next (nativeIntegerProbeHeaderEvent_step allocations valid heap p 5 p.table tableRead) actual.1, by simp only [List.length_cons]; omega⟩
  | next tableRead scan missing tail ih =>
    have actual := nativeIntegerProbeScanRun_memory allocations valid heap p entries scan
    exact ⟨.next (nativeIntegerProbeHeaderEvent_step allocations valid heap p 5 p.table tableRead) (nativeAtomicByteRun_append actual.1 ih.1), by
      simp only [List.length_cons, List.length_append, nativeIntegerProbePositionsWeight_append]; omega⟩

theorem nativeIntegerProbeRoundsRun_of_probe (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerProbeTableFields allocations heap p entries)
    {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 p.tableBits (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash state answer positions rounds comparisons)
    (inside : state.index < nativeIntegerProbeCapacity p) :
    ∃ events, NativeIntegerProbeRoundsRun allocations heap p entries state answer positions rounds comparisons events := by
  induction run with
  | @found state answer hit =>
    obtain ⟨events, scan⟩ := nativeIntegerProbeScanRun_exists allocations valid heap heapValid p entries fields (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)
      (by intro index present; rw [fields.capacity]; exact pythonSetProbeWindow_indices _ _ inside index present)
    exact ⟨_, .found fields.common.tableRead scan hit⟩
  | @next state answer positions rounds comparisons missing tail ih =>
    obtain ⟨events, scan⟩ := nativeIntegerProbeScanRun_exists allocations valid heap heapValid p entries fields (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)
      (by intro index present; rw [fields.capacity]; exact pythonSetProbeWindow_indices _ _ inside index present)
    obtain ⟨tailEvents, actualTail⟩ := ih (pythonSetProbeAdvance_inside 64 p.tableBits state)
    exact ⟨_, .next fields.common.tableRead scan missing actualTail⟩

inductive NativeIntegerProbeLookupRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) : Nat × Bool → List Nat → Nat → Nat → List NativeAtomicByteEvent → Prop where
  | begin {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent} :
      NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 4 (nativeIntegerProbeMask p) →
      NativeIntegerProbeRoundsRun allocations heap p entries (pythonSetProbeInitial p.tableBits (nativeIntegerProbeHashWord p)) answer positions rounds comparisons events →
      NativeIntegerProbeLookupRun allocations heap p entries answer positions rounds comparisons (nativeIntegerProbeHeaderEvent p 4 (nativeIntegerProbeMask p) :: events)

theorem nativeIntegerProbeLookupRun_spec (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerProbeLookupRun allocations heap p entries answer positions rounds comparisons events) :
    PythonSetProbeRun (sourceSetProbeArray entries) 64 p.tableBits (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash
      (pythonSetProbeInitial p.tableBits (nativeIntegerProbeHashWord p)) answer positions rounds comparisons := by
  cases run with
  | begin maskRead actual => exact nativeIntegerProbeRoundsRun_spec allocations heap p entries actual

theorem nativeIntegerProbeLookupRun_memory (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerProbeLookupRun allocations heap p entries answer positions rounds comparisons events) :
    NativeAtomicByteRun allocations heap events allocations heap ∧ events.length ≤ 1 + rounds + nativeIntegerProbePositionsWeight p entries positions := by
  cases run with
  | begin maskRead actual =>
    have memory := nativeIntegerProbeRoundsRun_memory allocations valid heap p entries actual
    exact ⟨.next (nativeIntegerProbeHeaderEvent_step allocations valid heap p 4 (nativeIntegerProbeMask p) maskRead) memory.1, by simp only [List.length_cons]; omega⟩

theorem nativeIntegerProbeLookupRun_bounded (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (fields : NativeIntegerProbeTableFields allocations heap p entries) (signed : p.tableBits ≤ 63)
    (space : pythonSetFilledSlots (entries.map sourceSetProbeSlot) < entries.length)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerProbeLookupRun allocations heap p entries answer positions rounds comparisons events) :
    rounds ≤ 13 + entries.length ∧ positions.length ≤ 10 * (13 + entries.length) ∧ comparisons ≤ positions.length ∧
      ∀ position, position ∈ positions → position < entries.length ∧ position + 9 < 2 ^ 64 := by
  exact sourceSetProbeArray_lookup_bounded entries p.tableBits signed fields.capacity space (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash
    (nativeIntegerProbeHashWord p) (nativeSigned64Encode_bound p.hash fields.common.hashValid) (nativeIntegerProbeLookupRun_spec allocations heap p entries run)

theorem nativeIntegerProbeLookupRun_native (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (fields : NativeIntegerProbeTableFields allocations heap p entries)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerProbeLookupRun allocations heap p entries answer positions rounds comparisons events) :
    PythonSetProbeRun (nativeSetProbeArray (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.table) 64 p.tableBits
      (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeInitial p.tableBits (nativeIntegerProbeHashWord p)) answer positions rounds comparisons :=
  nativeSetProbeRun_lift (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.table entries fields.represented p.tableBits fields.capacity
    (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (nativeIntegerProbeHashWord p) (nativeIntegerProbeLookupRun_spec allocations heap p entries run)

theorem nativeIntegerProbeLookupRun_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerProbeTableFields allocations heap p entries) (signed : p.tableBits ≤ 63)
    (space : pythonSetFilledSlots (entries.map sourceSetProbeSlot) < entries.length) :
    ∃ answer positions rounds comparisons events,
      NativeIntegerProbeLookupRun allocations heap p entries answer positions rounds comparisons events ∧
      NativeAtomicByteRun allocations heap events allocations heap ∧
      events.length ≤ 1 + rounds + nativeIntegerProbePositionsWeight p entries positions ∧
      rounds ≤ 13 + entries.length ∧ positions.length ≤ 10 * (13 + entries.length) ∧ comparisons ≤ positions.length ∧
      ∀ position, position ∈ positions → position < entries.length ∧ position + 9 < 2 ^ 64 := by
  obtain ⟨answer, positions, rounds, comparisons, logical, bound⟩ := sourceSetProbeArray_lookup_exists entries p.tableBits signed fields.capacity space
    (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (nativeIntegerProbeHashWord p) (nativeSigned64Encode_bound p.hash fields.common.hashValid)
  obtain ⟨events, actualRounds⟩ := nativeIntegerProbeRoundsRun_of_probe allocations valid heap heapValid p entries fields logical (pythonSetProbeInitial_inside p.tableBits (nativeIntegerProbeHashWord p))
  have actual := NativeIntegerProbeLookupRun.begin fields.common.maskRead actualRounds
  have memory := nativeIntegerProbeLookupRun_memory allocations valid heap p entries actual
  exact ⟨answer, positions, rounds, comparisons, _, actual, memory.1, memory.2, bound⟩

end LNF.Reducible
