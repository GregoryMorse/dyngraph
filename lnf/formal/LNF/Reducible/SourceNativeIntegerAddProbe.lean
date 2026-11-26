module

public import LNF.Reducible.SourceNativeIntegerAddScan

public section

/-! Complete normal frozen add probing, before outer query reference and
terminal writes. Actual current mask/table loads, add-specific entries and
last-dummy register span every literal wrapped round. Ordinary initial table
space derives termination and the selected insertion target internally. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

inductive NativeIntegerAddRoundsRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) : PythonSetProbeState → Option Nat → Nat × Bool → List Nat → Nat → Nat → Option Nat → List NativeAtomicByteEvent → Prop where
  | found {free : Option Nat} {state : PythonSetProbeState} {answer : Nat × Bool} {events : List NativeAtomicByteEvent} :
      NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 5 p.table →
      NativeIntegerAddScanRun allocations heap p entries free (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).1
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.2 (nativeIntegerAddFreeSlots entries (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1 free) events →
      (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).1 = some answer →
      NativeIntegerAddRoundsRun allocations heap p entries state free answer
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1 1
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.2 (nativeIntegerAddFreeSlots entries (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1 free)
        (nativeIntegerProbeHeaderEvent p 5 p.table :: events)
  | next {free resultFree : Option Nat} {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events tailEvents : List NativeAtomicByteEvent} :
      NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 5 p.table →
      NativeIntegerAddScanRun allocations heap p entries free (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).1
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1
        (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.2 (nativeIntegerAddFreeSlots entries (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1 free) events →
      (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).1 = none →
      NativeIntegerAddRoundsRun allocations heap p entries (pythonSetProbeAdvance 64 p.tableBits state) (nativeIntegerAddFreeSlots entries (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1 free) answer positions rounds comparisons resultFree tailEvents →
      NativeIntegerAddRoundsRun allocations heap p entries state free answer
        ((pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1 ++ positions)
        (rounds + 1) ((pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.2 + comparisons) resultFree
        (nativeIntegerProbeHeaderEvent p 5 p.table :: (events ++ tailEvents))

theorem nativeIntegerAddRoundsRun_spec (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) {free resultFree : Option Nat} {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddRoundsRun allocations heap p entries state free answer positions rounds comparisons resultFree events) :
    PythonSetProbeRun (sourceSetProbeArray entries) 64 p.tableBits (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash state answer positions rounds comparisons := by
  induction run with
  | found tableRead scan hit => exact .found hit
  | next tableRead scan missing tail ih => exact .next missing ih

theorem nativeIntegerAddRoundsRun_memory (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    {free resultFree : Option Nat} {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddRoundsRun allocations heap p entries state free answer positions rounds comparisons resultFree events) :
    NativeAtomicByteRun allocations heap events allocations heap ∧ events.length ≤ rounds + nativeIntegerProbePositionsWeight p entries positions := by
  induction run with
  | found tableRead scan hit =>
    have actual := nativeIntegerAddScanRun_memory allocations valid heap p entries scan
    exact ⟨.next (nativeIntegerProbeHeaderEvent_step allocations valid heap p 5 p.table tableRead) actual.1, by simp only [List.length_cons]; omega⟩
  | next tableRead scan missing tail ih =>
    have actual := nativeIntegerAddScanRun_memory allocations valid heap p entries scan
    exact ⟨.next (nativeIntegerProbeHeaderEvent_step allocations valid heap p 5 p.table tableRead) (nativeAtomicByteRun_append actual.1 ih.1), by
      simp only [List.length_cons, List.length_append, nativeIntegerProbePositionsWeight_append]; omega⟩

theorem nativeIntegerAddRoundsRun_of_probe (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerProbeTableFields allocations heap p entries)
    {state : PythonSetProbeState} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat}
    (run : PythonSetProbeRun (sourceSetProbeArray entries) 64 p.tableBits (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash state answer positions rounds comparisons)
    (inside : state.index < nativeIntegerProbeCapacity p) (free : Option Nat) :
    ∃ events, NativeIntegerAddRoundsRun allocations heap p entries state free answer positions rounds comparisons (nativeIntegerAddFreeSlots entries positions free) events := by
  induction run generalizing free with
  | @found state answer hit =>
    obtain ⟨events, scan⟩ := nativeIntegerAddScanRun_exists allocations valid heap heapValid p entries fields (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)
      (by intro index present; rw [fields.capacity]; exact pythonSetProbeWindow_indices _ _ inside index present) free
    exact ⟨_, .found fields.common.tableRead scan hit⟩
  | @next state answer positions rounds comparisons missing tail ih =>
    obtain ⟨events, scan⟩ := nativeIntegerAddScanRun_exists allocations valid heap heapValid p entries fields (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)
      (by intro index present; rw [fields.capacity]; exact pythonSetProbeWindow_indices _ _ inside index present) free
    obtain ⟨tailEvents, actualTail⟩ := ih (pythonSetProbeAdvance_inside 64 p.tableBits state) (nativeIntegerAddFreeSlots entries (pythonSetProbeScan (sourceSetProbeArray entries) (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeWindow (nativeIntegerProbeCapacity p) state.index)).2.1 free)
    exact ⟨_, by simpa only [nativeIntegerAddFreeSlots_append, nativeIntegerProbeCapacity] using NativeIntegerAddRoundsRun.next fields.common.tableRead scan missing actualTail⟩

inductive NativeIntegerAddProbeRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) : Nat × Bool → List Nat → Nat → Nat → Option Nat → List NativeAtomicByteEvent → Prop where
  | begin {resultFree : Option Nat} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent} :
      NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 4 (nativeIntegerProbeMask p) →
      NativeIntegerAddRoundsRun allocations heap p entries (pythonSetProbeInitial p.tableBits (nativeIntegerProbeHashWord p)) none answer positions rounds comparisons resultFree events →
      NativeIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons resultFree (nativeIntegerProbeHeaderEvent p 4 (nativeIntegerProbeMask p) :: events)

theorem nativeIntegerAddProbeRun_spec (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) {resultFree : Option Nat} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons resultFree events) :
    PythonSetProbeRun (sourceSetProbeArray entries) 64 p.tableBits (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash
      (pythonSetProbeInitial p.tableBits (nativeIntegerProbeHashWord p)) answer positions rounds comparisons := by
  cases run with
  | begin maskRead actual => exact nativeIntegerAddRoundsRun_spec allocations heap p entries actual

theorem nativeIntegerAddProbeRun_memory (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    {resultFree : Option Nat} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons resultFree events) :
    NativeAtomicByteRun allocations heap events allocations heap ∧ events.length ≤ 1 + rounds + nativeIntegerProbePositionsWeight p entries positions := by
  cases run with
  | begin maskRead actual =>
    have memory := nativeIntegerAddRoundsRun_memory allocations valid heap p entries actual
    exact ⟨.next (nativeIntegerProbeHeaderEvent_step allocations valid heap p 4 (nativeIntegerProbeMask p) maskRead) memory.1, by simp only [List.length_cons]; omega⟩

theorem nativeIntegerAddProbeRun_bounded (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (fields : NativeIntegerProbeTableFields allocations heap p entries) (signed : p.tableBits ≤ 63)
    (space : pythonSetFilledSlots (entries.map sourceSetProbeSlot) < entries.length)
    {resultFree : Option Nat} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons resultFree events) :
    rounds ≤ 13 + entries.length ∧ positions.length ≤ 10 * (13 + entries.length) ∧ comparisons ≤ positions.length ∧
      ∀ position, position ∈ positions → position < entries.length ∧ position + 9 < 2 ^ 64 := by
  exact sourceSetProbeArray_lookup_bounded entries p.tableBits signed fields.capacity space (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash
    (nativeIntegerProbeHashWord p) (nativeSigned64Encode_bound p.hash fields.common.hashValid) (nativeIntegerAddProbeRun_spec allocations heap p entries run)

theorem nativeIntegerAddProbeRun_native (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (fields : NativeIntegerProbeTableFields allocations heap p entries)
    {resultFree : Option Nat} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons resultFree events) :
    PythonSetProbeRun (nativeSetProbeArray (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.table) 64 p.tableBits
      (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (pythonSetProbeInitial p.tableBits (nativeIntegerProbeHashWord p)) answer positions rounds comparisons :=
  nativeSetProbeRun_lift (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.table entries fields.represented p.tableBits fields.capacity
    (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (nativeIntegerProbeHashWord p) (nativeIntegerAddProbeRun_spec allocations heap p entries run)

theorem nativeIntegerAddProbeRun_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerProbeTableFields allocations heap p entries) (signed : p.tableBits ≤ 63)
    (space : pythonSetFilledSlots (entries.map sourceSetProbeSlot) < entries.length) :
    ∃ answer positions rounds comparisons events,
      NativeIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons (nativeIntegerAddFreeSlots entries positions none) events ∧
      NativeAtomicByteRun allocations heap events allocations heap ∧
      events.length ≤ 1 + rounds + nativeIntegerProbePositionsWeight p entries positions ∧
      rounds ≤ 13 + entries.length ∧ positions.length ≤ 10 * (13 + entries.length) ∧ comparisons ≤ positions.length ∧
      ∀ position, position ∈ positions → position < entries.length ∧ position + 9 < 2 ^ 64 := by
  obtain ⟨answer, positions, rounds, comparisons, logical, bound⟩ := sourceSetProbeArray_lookup_exists entries p.tableBits signed fields.capacity space
    (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (nativeIntegerProbeHashWord p) (nativeSigned64Encode_bound p.hash fields.common.hashValid)
  obtain ⟨events, actualRounds⟩ := nativeIntegerAddRoundsRun_of_probe allocations valid heap heapValid p entries fields logical (pythonSetProbeInitial_inside p.tableBits (nativeIntegerProbeHashWord p)) none
  have actual := NativeIntegerAddProbeRun.begin fields.common.maskRead actualRounds
  have memory := nativeIntegerAddProbeRun_memory allocations valid heap p entries actual
  exact ⟨answer, positions, rounds, comparisons, _, actual, memory.1, memory.2, bound⟩

theorem nativeIntegerAddRoundsRun_freeslot (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) {free resultFree : Option Nat} {state : PythonSetProbeState} {answer : Nat × Bool}
    {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddRoundsRun allocations heap p entries state free answer positions rounds comparisons resultFree events) :
    resultFree = nativeIntegerAddFreeSlots entries positions free := by
  induction run with
  | found tableRead scan hit => rfl
  | next tableRead scan missing tail ih => simpa only [nativeIntegerAddFreeSlots_append] using ih

theorem nativeIntegerAddProbeRun_freeslot (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) {resultFree : Option Nat} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons resultFree events) :
    resultFree = nativeIntegerAddFreeSlots entries positions none := by
  cases run with
  | begin maskRead actual => exact nativeIntegerAddRoundsRun_freeslot allocations heap p entries actual

theorem nativeIntegerAddProbeRun_last_dummy (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) {resultFree : Option Nat} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons resultFree events) (index : Nat) (selected : resultFree = some index) :
    ∃ before after, positions = before ++ index :: after ∧ sourceSetProbeArray entries index = .dummy ∧
      ∀ later, later ∈ after → sourceSetProbeArray entries later ≠ .dummy := by
  have history := nativeIntegerAddFreeSlots_last entries positions none
  rw [← nativeIntegerAddProbeRun_freeslot allocations heap p entries run, selected] at history
  rcases history with ⟨impossible, clean⟩ | ⟨before, last, after, same, split, dummy, clean⟩
  · cases impossible
  · have sameIndex : index = last := Option.some.inj same
    subst last
    exact ⟨before, after, split, dummy, clean⟩

@[expose] def nativeIntegerAddTarget (answer : Nat × Bool) (free : Option Nat) : Nat :=
  if answer.2 then answer.1 else free.getD answer.1

theorem nativeIntegerAddProbeRun_target (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (fields : NativeIntegerProbeTableFields allocations heap p entries)
    {resultFree : Option Nat} {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddProbeRun allocations heap p entries answer positions rounds comparisons resultFree events) (missing : answer.2 = false) :
    nativeIntegerAddTarget answer resultFree < entries.length ∧
      ((resultFree = none ∧ sourceSetProbeArray entries (nativeIntegerAddTarget answer resultFree) = .empty) ∨
        (∃ index, resultFree = some index ∧ nativeIntegerAddTarget answer resultFree = index ∧ sourceSetProbeArray entries index = .dummy)) := by
  have logical := nativeIntegerAddProbeRun_spec allocations heap p entries run
  cases free : resultFree with
  | none =>
    have inside := sourceSetProbeRun_answer_inside entries p.tableBits fields.capacity (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (nativeIntegerProbeHashWord p) logical
    have unused := sourceSetProbeRun_unused entries p.tableBits (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash (nativeIntegerProbeHashWord p) logical missing
    simpa only [nativeIntegerAddTarget, missing, Bool.false_eq_true, ite_false, free, Option.getD_none] using And.intro inside (Or.inl (And.intro free unused))
  | some index =>
    obtain ⟨before, after, split, dummy, clean⟩ := nativeIntegerAddProbeRun_last_dummy allocations heap p entries run index free
    have present : index ∈ positions := by rw [split]; simp
    have inside := pythonSetProbeRun_indices _ 64 p.tableBits _ _ _ logical (pythonSetProbeInitial_inside p.tableBits (nativeIntegerProbeHashWord p)) index present
    have insideEntries : index < entries.length := by change index < nativeIntegerProbeCapacity p at inside; rwa [fields.capacity]
    have target : nativeIntegerAddTarget answer (some index) = index := by simp only [nativeIntegerAddTarget, missing, Bool.false_eq_true, ite_false, Option.getD_some]
    exact ⟨by rw [target]; exact insideEntries, Or.inr ⟨index, rfl, target, dummy⟩⟩

end LNF.Reducible
