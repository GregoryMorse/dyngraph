module

public import LNF.Reducible.SourceNativeIntegerAddMutationFrame

public section

/-! Ordinary initial data construct the pinned query/probe and both terminal
episodes. The virgin result is represented using its CURRENT byte decoder,
with retained query count, successful operand decoding, allocation/storage
and exact incremented metadata derived from the actual selected unused slot.
Guard/resize and whole graph/caller readiness are subsequent obligations. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerAddVirginCurrentPost (allocations : List NativeWordBuffer) (heap after : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (count index : Nat) : Prop where
  writes : NativeOwnedByteLibraryRun allocations
    ((nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table state.array.entries.length index p.queryPointer p.hash).map nativeWordMemoryEventBytes)
    (nativeIntegerAddHeldHeap heap p count) after
  matching : nativeAlignedByteWordHeap after = nativeSetAddPrefix (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count))
    p.dummy p.object p.table index (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash
  byteValid : NativeByteHeapValid after
  represented : NativeSetStoredWords (nativeAlignedByteWordHeap after) p.dummy (nativeLongDecodedValue after) p.object p.table
    (sourceSetStoredAdded state (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash index)
  storage : NativeSetStorage allocations p.object p.table
    (sourceSetStoredAdded state (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash index).array.entries.length
  counts : SourceSetStoredMatches (sourceSetStoredAdded state (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash index)
  allocation : SourceSetArrayAllocationValid 16 (sourceSetStoredAdded state (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash index).array
  queryFields : NativeLongFields allocations after p.queryPointer (p.sizes p.queryPointer) (p.digits p.queryPointer)
  queryValue : nativeLongDecodedValue after p.queryPointer = nativeLongDecodedValue heap p.queryPointer
  oldKeys : ∀ slot, slot < state.array.entries.length → ∀ value pointer hash,
    sourceSetProbeArray state.array.entries slot = .active value pointer hash →
      nativeLongObjectValue after pointer = some value ∧ nativeLongDecodedValue after pointer = value
  retained : nativeAlignedByteWordHeap after p.queryPointer = some (count + 1)

theorem nativeIntegerAddQueryProbeRun_virgin_current (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries) (geometry : NativeIntegerAddQueryGeometry p state.array.entries)
    (mutationGeometry : NativeIntegerAddMutationGeometry p state.array.entries)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state)
    (storage : NativeSetStorage allocations p.object p.table state.array.entries.length)
    (countMatch : SourceSetStoredMatches state) (allocation : SourceSetArrayAllocationValid 16 state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries))
    (dummyPositive : 0 < p.dummy) (dummyBound : p.dummy < 2 ^ 64) (queryNotDummy : p.queryPointer ≠ p.dummy) (count : Nat)
    (queryOwned : NativeWordOwns allocations (nativeReferenceCountBuffer p.queryPointer))
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddQueryProbeRun allocations heap p state.array.entries count answer positions rounds comparisons events)
    (missing : answer.2 = false) :
    ∃ after, NativeIntegerAddVirginCurrentPost allocations heap after p state count answer.1 ∧
      NativeAtomicByteRun allocations heap
        (events ++ (nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table state.array.entries.length answer.1 p.queryPointer p.hash).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) allocations after ∧
      (events ++ (nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table state.array.entries.length answer.1 p.queryPointer p.hash).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))).length ≤
        9 + rounds + nativeIntegerProbePositionsWeight p state.array.entries positions := by
  have source := nativeIntegerAddQueryProbeRun_spec allocations heap p state.array.entries count fields.common.queryFields run
  have inside := sourceSetProbeRun_answer_inside state.array.entries p.tableBits fields.capacity _ p.queryPointer p.hash (nativeIntegerProbeHashWord p) source
  have unused := sourceSetProbeRun_unused state.array.entries p.tableBits _ p.queryPointer p.hash (nativeIntegerProbeHashWord p) source missing
  have held := nativeIntegerQuery_stored_frame heap p state represented geometry count
  have prefixRun := nativeSetAddPrefix_owned allocations (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.dummy (nativeLongDecodedValue heap)
    p.object p.table state held storage answer.1 inside (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash
  obtain ⟨after, matching, writes⟩ := nativeOwnedMemoryRun_library_bytes allocations valid prefixRun (nativeIntegerAddHeldHeap heap p count) rfl
  have counters := nativeSetStored_counter_bounds 16 (by decide) state countMatch allocation metadata
  have pointerBound := (nativeWordOwns_valid allocations valid (nativeReferenceCountBuffer p.queryPointer) queryOwned).2.2
  change p.queryPointer + 8 < 2 ^ 64 at pointerBound
  have entryValid : NativeSetEntryValid p.dummy (nativeLongDecodedValue heap) (.active (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash) :=
    ⟨by have nonzero := fields.common.queryNonzero; omega, by omega, queryNotDummy, rfl, fields.common.hashValid, fields.common.hashNotDummy⟩
  have wider : 2 ^ 63 < 2 ^ 64 := by decide
  have static := nativeSetAddPrefix_stored _ p.dummy dummyPositive dummyBound (nativeLongDecodedValue heap) p.object p.table state held storage.2.2
    answer.1 inside _ p.queryPointer p.hash entryValid (by omega) (by omega)
  rw [← matching] at static
  have currentFields := nativeIntegerAddVirgin_current_fields allocations heap after p state.array.entries fields geometry mutationGeometry count answer.1 inside writes
  have values := nativeIntegerAddVirgin_current_values allocations heap after p state.array.entries fields geometry mutationGeometry count answer.1 inside writes
  have current := nativeIntegerStored_value_change (nativeAlignedByteWordHeap after) p.dummy (nativeLongDecodedValue heap) (nativeLongDecodedValue after)
    p.object p.table _ static (by
      intro slot slotInside value pointer hash active
      change slot < (sourceSetProbeWrite state.array.entries answer.1 (.active (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash)).length at slotInside
      rw [sourceSetProbeWrite_length] at slotInside
      change sourceSetProbeArray (sourceSetProbeWrite state.array.entries answer.1 (.active (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash)) slot = .active value pointer hash at active
      by_cases same : answer.1 = slot
      · subst slot
        rw [sourceSetProbeWrite_self _ _ _ inside] at active
        cases active
        exact values.2.1
      · rw [sourceSetProbeWrite_other _ _ _ _ same] at active
        exact (values.2.2 slot slotInside value pointer hash active).2)
  have countAfter : SourceSetStoredMatches (sourceSetStoredAdded state (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash answer.1) := by
    have actualCounts := sourceSetProbeWrite_add_counts state.array.entries answer.1 inside unused (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash
    change (⟨state.metadata.capacity, state.metadata.used + 1, state.metadata.filled + 1⟩ : PythonSetMetadata) = _
    rw [countMatch]
    exact actualCounts.symm
  have storageAfter : NativeSetStorage allocations p.object p.table (sourceSetStoredAdded state (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash answer.1).array.entries.length := by
    change NativeSetStorage allocations p.object p.table (sourceSetProbeWrite state.array.entries answer.1 _).length
    rw [sourceSetProbeWrite_length]
    exact storage
  have allocationAfter := sourceSetArrayAllocationValid_write 16 state.array allocation
    (sourceSetProbeWrite state.array.entries answer.1 (.active (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash)) (sourceSetProbeWrite_length _ _ _)
  have acquiredValid := nativeByteStoreLE_valid heap heapValid p.queryPointer 8 (count + 1)
  have retained := nativeIntegerAddQueryProbeRun_retained_count allocations heap p state.array.entries count run
  have aligned := (nativeWordOwns_valid allocations valid (nativeReferenceCountBuffer p.queryPointer) queryOwned).2.1
  have finalCount : nativeAlignedByteWordHeap after p.queryPointer = some (count + 1) := by
    rw [matching, nativeIntegerAddVirginHeap_query_frame _ p state.array.entries geometry answer.1 inside _, nativeAlignedByteWordHeap_at _ p.queryPointer aligned]
    exact retained.1
  have prefixAtomic := nativeByteLibraryLifetimeRun_atomic (nativeOwnedByteLibraryRun_lifetime allocations writes)
  have memory := nativeIntegerAddQueryProbeRun_memory allocations valid heap p state.array.entries count run
  refine ⟨after, ⟨writes, matching, nativeOwnedByteLibraryRun_valid allocations writes acquiredValid, current, storageAfter, countAfter,
    allocationAfter, currentFields.1, values.2.1, values.2.2, finalCount⟩,
    nativeAtomicByteRun_append memory.1 (by simpa only [List.map_map, Function.comp_def] using prefixAtomic), ?_⟩
  simp only [List.length_append, List.length_map, nativeSetAddPrefix_events, List.length_cons, List.length_nil] at *
  omega

theorem nativePinnedIntegerAddCurrentTerminals_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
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
      (answer.2 = false → ∃ after, NativeIntegerAddVirginCurrentPost allocations heap after p state count answer.1 ∧
        NativeAtomicByteRun allocations heap
          (events ++ (nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table state.array.entries.length answer.1 p.queryPointer p.hash).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) allocations after ∧
        (events ++ (nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table state.array.entries.length answer.1 p.queryPointer p.hash).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))).length ≤
          9 + rounds + nativeIntegerProbePositionsWeight p state.array.entries positions) := by
  obtain ⟨answer, positions, rounds, comparisons, events, run, memory, payloadBound, bounds⟩ :=
    nativeIntegerAddQueryProbeRun_exists allocations valid heap heapValid p state.array.entries fields geometry signed metadata.2.1 count queryRead positive bounded
  exact ⟨answer, positions, rounds, comparisons, events, run, bounds.1, bounds.2.1, bounds.2.2,
    nativeIntegerAddQueryProbeRun_existing_return allocations valid heap heapValid p state.array.entries count run,
    nativeIntegerAddQueryProbeRun_virgin_current allocations valid heap heapValid p state fields geometry mutationGeometry represented storage
      countMatch allocation metadata dummyPositive dummyBound queryNotDummy count queryRead.owned run⟩

end LNF.Reducible
