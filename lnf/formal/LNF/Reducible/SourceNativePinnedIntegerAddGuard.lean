module

public import LNF.Reducible.SourceNativeIntegerAddCurrentTerminal

public section

/-! Literal pinned found_unused tail BEFORE set_table_resize. The guard
reloads fill once and uses the saved local mask. The resize expression reads
used in its test and selected multiplication, retaining both observations.
Ordinary initial allocation/count bounds derive signed multiplication room.
No allocator/resize/error/graph-ready conclusion is asserted at this handoff. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

def nativePinnedIntegerAddGuardValue (p : NativeIntegerProbeParameters) (filled : Nat) : Bool :=
  decide ((filled * 5) % 2 ^ 64 < (nativeIntegerProbeMask p * 3) % 2 ^ 64)

def nativePinnedIntegerAddMinimumValue (used : Nat) : Nat :=
  if 50000 < used then used * 2 else used * 4

theorem nativePinnedIntegerAddMinimumValue_projection (used : Nat) :
    nativePinnedIntegerAddMinimumValue used = pythonSetAddMinimum used := by
  simp only [nativePinnedIntegerAddMinimumValue, pythonSetAddMinimum, Nat.mul_comm]

inductive NativePinnedIntegerAddGuardRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) : Option Nat → List NativeAtomicByteEvent → Prop where
  | stay (filled : Nat) :
      NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 2 filled →
      nativePinnedIntegerAddGuardValue p filled = true →
      NativePinnedIntegerAddGuardRun allocations heap p none [nativeIntegerProbeHeaderEvent p 2 filled]
  | resize (filled used : Nat) :
      NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 2 filled →
      nativePinnedIntegerAddGuardValue p filled = false →
      NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 3 used →
      used < 2 ^ 63 → nativePinnedIntegerAddMinimumValue used < 2 ^ 63 →
      NativePinnedIntegerAddGuardRun allocations heap p (some (nativePinnedIntegerAddMinimumValue used))
        [nativeIntegerProbeHeaderEvent p 2 filled, nativeIntegerProbeHeaderEvent p 3 used, nativeIntegerProbeHeaderEvent p 3 used]

theorem nativePinnedIntegerAddGuardRun_memory (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) {minimum : Option Nat} {events : List NativeAtomicByteEvent}
    (run : NativePinnedIntegerAddGuardRun allocations heap p minimum events) :
    NativeAtomicByteRun allocations heap events allocations heap ∧
      events.length = (if minimum.isSome then 3 else 1) := by
  cases run with
  | stay filled read guard =>
    exact ⟨.next (nativeIntegerProbeHeaderEvent_step allocations valid heap p 2 filled read) (.done allocations heap), rfl⟩
  | resize filled used read guard usedRead usedBound minimumBound =>
    exact ⟨.next (nativeIntegerProbeHeaderEvent_step allocations valid heap p 2 filled read)
      (.next (nativeIntegerProbeHeaderEvent_step allocations valid heap p 3 used usedRead)
        (.next (nativeIntegerProbeHeaderEvent_step allocations valid heap p 3 used usedRead) (.done allocations heap))), rfl⟩

theorem nativeIntegerProbeMask_stored (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int)
    (capacity : state.array.entries.length = 2 ^ p.tableBits) (countMatch : SourceSetStoredMatches state) :
    nativeIntegerProbeMask p = state.metadata.capacity - 1 := by
  rw [countMatch]
  change 2 ^ p.tableBits - 1 = state.array.entries.length - 1
  rw [capacity]

theorem nativePinnedIntegerAddGuardValue_stored (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int)
    (capacity : state.array.entries.length = 2 ^ p.tableBits) (countMatch : SourceSetStoredMatches state) :
    nativePinnedIntegerAddGuardValue p (state.metadata.filled + 1) = true ↔ SourceSetStoredGuard state := by
  unfold nativePinnedIntegerAddGuardValue
  rw [nativeIntegerProbeMask_stored p state capacity countMatch]
  exact decide_eq_true_iff

theorem nativePinnedIntegerAddGuard_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (query : Int) (index : Nat)
    (capacity : state.array.entries.length = 2 ^ p.tableBits)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table
      (sourceSetStoredAdded state query p.queryPointer p.hash index))
    (storage : NativeSetStorage allocations p.object p.table state.array.entries.length)
    (countMatch : SourceSetStoredMatches state) (allocation : SourceSetArrayAllocationValid 16 state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries)) :
    ∃ minimum events, NativePinnedIntegerAddGuardRun allocations heap p minimum events ∧
      NativeAtomicByteRun allocations heap events allocations heap ∧
      events.length = (if minimum.isSome then 3 else 1) ∧
      (minimum = none ↔ SourceSetStoredGuard state) ∧
      (minimum.isSome = true → minimum = some (sourceSetStoredMinimum state) ∧ sourceSetStoredMinimum state < 2 ^ 63) := by
  have headerOwned := nativeWordOwns_subview allocations _ _ storage.1 (nativeSetHeader_subview p.object)
  have fillRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 2 (state.metadata.filled + 1) :=
    ⟨headerOwned, by change 2 < 8; decide, represented.1⟩
  have usedRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeSetHeaderBuffer p.object) 3 (state.metadata.used + 1) :=
    ⟨headerOwned, by change 3 < 8; decide, represented.2.1⟩
  have counters := nativeSetStored_counter_bounds 16 (by decide) state countMatch allocation metadata
  have minimumBound : sourceSetStoredMinimum state < 2 ^ 63 := by
    have bound := sourceSetArrayAllocationValid_add_minimum 16 (by decide) state.array allocation metadata
    change pythonSetAddMinimum (state.metadata.used + 1) < 2 ^ 63
    rw [countMatch]
    exact bound
  have guardSame := nativePinnedIntegerAddGuardValue_stored p state capacity countMatch
  by_cases stay : SourceSetStoredGuard state
  · have run := NativePinnedIntegerAddGuardRun.stay (allocations := allocations) (heap := heap) (p := p)
      (state.metadata.filled + 1) fillRead (guardSame.mpr stay)
    have memory := nativePinnedIntegerAddGuardRun_memory allocations valid heap p run
    exact ⟨none, _, run, memory.1, memory.2, by simp [stay], by simp⟩
  · have guardFalse : nativePinnedIntegerAddGuardValue p (state.metadata.filled + 1) = false := by
      cases value : nativePinnedIntegerAddGuardValue p (state.metadata.filled + 1) with
      | false => rfl
      | true => exact False.elim (stay (guardSame.mp value))
    have projection := nativePinnedIntegerAddMinimumValue_projection (state.metadata.used + 1)
    have run := NativePinnedIntegerAddGuardRun.resize (allocations := allocations) (heap := heap) (p := p)
      (state.metadata.filled + 1) (state.metadata.used + 1) fillRead guardFalse usedRead counters.2.1
      (by rw [projection]; exact minimumBound)
    have memory := nativePinnedIntegerAddGuardRun_memory allocations valid heap p run
    exact ⟨_, _, run, memory.1, memory.2, by simp [stay], by intro present; exact ⟨congrArg some projection, minimumBound⟩⟩

theorem nativePinnedIntegerAddCurrentGuard_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries) (geometry : NativeIntegerAddQueryGeometry p state.array.entries)
    (mutationGeometry : NativeIntegerAddMutationGeometry p state.array.entries)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state)
    (storage : NativeSetStorage allocations p.object p.table state.array.entries.length)
    (countMatch : SourceSetStoredMatches state) (allocation : SourceSetArrayAllocationValid 16 state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries)) (signed : p.tableBits ≤ 63)
    (dummyPositive : 0 < p.dummy) (dummyBound : p.dummy < 2 ^ 64) (queryNotDummy : p.queryPointer ≠ p.dummy) (count : Nat)
    (queryRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeReferenceCountBuffer p.queryPointer) 0 count)
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63) :
    ∃ answer positions rounds comparisons events,
      NativeIntegerAddQueryProbeRun allocations heap p state.array.entries count answer positions rounds comparisons events ∧
      rounds ≤ 13 + state.array.entries.length ∧ positions.length ≤ 10 * (13 + state.array.entries.length) ∧ comparisons ≤ positions.length ∧
      (answer.2 = true → ∃ suffix,
        NativeByteCountRun allocations (nativeIntegerAddHeldHeap heap p count) p.queryPointer 8 false (count + 1) heap suffix ∧
        NativeAtomicByteRun allocations heap (events ++ suffix.map nativeAtomicScalarEvent) allocations heap ∧
        (events ++ suffix.map nativeAtomicScalarEvent).length ≤ 5 + rounds + nativeIntegerProbePositionsWeight p state.array.entries positions) ∧
      (answer.2 = false → ∃ after minimum guardEvents,
        NativeIntegerAddVirginCurrentPost allocations heap after p state count answer.1 ∧
        NativePinnedIntegerAddGuardRun allocations after p minimum guardEvents ∧
        NativeAtomicByteRun allocations heap
          ((events ++ (nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table state.array.entries.length answer.1 p.queryPointer p.hash).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) ++ guardEvents) allocations after ∧
        ((events ++ (nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table state.array.entries.length answer.1 p.queryPointer p.hash).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) ++ guardEvents).length ≤
          (if minimum.isSome then 12 else 10) + rounds + nativeIntegerProbePositionsWeight p state.array.entries positions ∧
        (minimum = none ↔ SourceSetStoredGuard state) ∧
        (minimum.isSome = true → minimum = some (sourceSetStoredMinimum state) ∧ sourceSetStoredMinimum state < 2 ^ 63)) := by
  obtain ⟨answer, positions, rounds, comparisons, events, run, roundBound, positionBound, compareBound, existing, missing⟩ :=
    nativePinnedIntegerAddCurrentTerminals_exists allocations valid heap heapValid p state fields geometry mutationGeometry represented storage
      countMatch allocation metadata signed dummyPositive dummyBound queryNotDummy count queryRead positive bounded
  refine ⟨answer, positions, rounds, comparisons, events, run, roundBound, positionBound, compareBound, existing, ?_⟩
  intro absent
  obtain ⟨after, post, prefixRun, prefixBound⟩ := missing absent
  obtain ⟨minimum, guardEvents, guardRun, guardMemory, length, classification, minimumBound⟩ :=
    nativePinnedIntegerAddGuard_exists allocations valid after p state _ answer.1 fields.capacity post.represented storage countMatch allocation metadata
  refine ⟨after, minimum, guardEvents, post, guardRun, nativeAtomicByteRun_append prefixRun guardMemory, ?_, classification, minimumBound⟩
  rw [List.length_append, length]
  cases minimum.isSome <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

end LNF.Reducible
