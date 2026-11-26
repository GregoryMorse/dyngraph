module

public import LNF.Reducible.SourceNativeIntegerAddQueryProbe

public section

/-! SAME acquired query/add probe reaches actual existing-key release,
the pinned virgin mutation prefix. Query counter
ownership/count is framed through terminal stores. Virgin guard/resize and
post-mutation decoded graph readiness remain explicit next stages. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerQuery_stored_frame (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state)
    (geometry : NativeIntegerAddQueryGeometry p state.array.entries) (count : Nat) :
    NativeSetStoredWords (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.dummy (nativeLongDecodedValue heap) p.object p.table state := by
  have header (field : Nat) (inside : field < 8) :
      nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count) (p.object + 8 * field) = nativeAlignedByteWordHeap heap (p.object + 8 * field) :=
    nativeIntegerQuery_word_frame heap p (count + 1) (nativeSetHeaderBuffer p.object) geometry.header _ (nativeWordAddress_member _ field inside)
  have tableSeparate : NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨(nativeSetTableBuffer p.table state.array.entries.length).base, 8 * (nativeSetTableBuffer p.table state.array.entries.length).words⟩ := by
    have original := geometry.table
    change p.queryPointer + 8 ≤ p.table ∨ p.table + 16 * state.array.entries.length ≤ p.queryPointer at original
    change p.queryPointer + 8 ≤ p.table ∨ p.table + 8 * (2 * state.array.entries.length) ≤ p.queryPointer
    omega
  exact ⟨(header 2 (by decide)).trans represented.1, (header 3 (by decide)).trans represented.2.1,
    (header 4 (by decide)).trans represented.2.2.1, (header 5 (by decide)).trans represented.2.2.2.1,
    nativeSetTableWords_frame _ _ p.dummy (nativeLongDecodedValue heap) p.table state.array.entries represented.2.2.2.2.1
      (nativeIntegerQuery_word_frame heap p (count + 1) _ tableSeparate), represented.2.2.2.2.2⟩

theorem nativeIntegerAddQueryProbeRun_existing_reference (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (count : Nat)
    (owned : NativeWordOwns allocations (nativeReferenceCountBuffer p.queryPointer))
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddQueryProbeRun allocations heap p entries count answer positions rounds comparisons events) (found : answer.2 = true) :
    NativeReferenceCountRun allocations (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.queryPointer false (count + 1) (nativeAlignedByteWordHeap heap) false
      [.read (nativeReferenceCountBuffer p.queryPointer) 0 (count + 1), .write (.store (nativeReferenceCountBuffer p.queryPointer) 0 count)] := by
  obtain ⟨suffix, release, memory, bound⟩ := nativeIntegerAddQueryProbeRun_existing_return allocations valid heap heapValid p entries count run found
  have positive : 0 < count := by cases run with | acquired positive acquire probe => exact positive
  have aligned := (nativeWordOwns_valid allocations valid (nativeReferenceCountBuffer p.queryPointer) owned).2.1
  have reference := nativeByteCountRun_reference_word allocations (nativeIntegerAddHeldHeap heap p count) p.queryPointer release owned aligned (by omega)
  have notLast : count + 1 ≠ 1 := by omega
  simpa only [Bool.false_eq_true, ite_false, notLast, decide_false, nativeReferenceCountResult, Nat.add_sub_cancel] using reference

theorem nativeIntegerAddQueryProbeRun_virgin_prefix (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries) (geometry : NativeIntegerAddQueryGeometry p state.array.entries) (count : Nat)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state)
    (storage : NativeSetStorage allocations p.object p.table state.array.entries.length)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddQueryProbeRun allocations heap p state.array.entries count answer positions rounds comparisons events)
    (missing : answer.2 = false) :
    ∃ after,
      nativeAlignedByteWordHeap after = nativeSetAddPrefix (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.dummy p.object p.table answer.1 (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash ∧
      NativeAtomicByteRun allocations heap
        (events ++ (nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table state.array.entries.length answer.1 p.queryPointer p.hash).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) allocations after ∧
      (events ++ (nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table state.array.entries.length answer.1 p.queryPointer p.hash).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))).length ≤ 9 + rounds + nativeIntegerProbePositionsWeight p state.array.entries positions := by
  have source := nativeIntegerAddQueryProbeRun_spec allocations heap p state.array.entries count fields.common.queryFields run
  have inside := sourceSetProbeRun_answer_inside state.array.entries p.tableBits fields.capacity _ p.queryPointer p.hash (nativeIntegerProbeHashWord p) source
  have unused := sourceSetProbeRun_unused state.array.entries p.tableBits _ p.queryPointer p.hash (nativeIntegerProbeHashWord p) source missing
  have held := nativeIntegerQuery_stored_frame heap p state represented geometry count
  have prefixRun := nativeSetAddPrefix_owned allocations (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.dummy (nativeLongDecodedValue heap) p.object p.table state held storage answer.1 inside (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash
  obtain ⟨after, matching, writes⟩ := nativeOwnedMemoryRun_library_bytes allocations valid prefixRun (nativeIntegerAddHeldHeap heap p count) rfl
  have atomic := nativeByteLibraryLifetimeRun_atomic (nativeOwnedByteLibraryRun_lifetime allocations writes)
  have memory := nativeIntegerAddQueryProbeRun_memory allocations valid heap p state.array.entries count run
  exact ⟨after, matching, nativeAtomicByteRun_append memory.1 (by simpa only [List.map_map, Function.comp_def] using atomic), by
    simp only [List.length_append, List.length_map, nativeSetAddPrefix_events, List.length_cons, List.length_nil] at *; omega⟩

theorem nativeIntegerAddVirginHeap_query_frame (heap : NativeWordHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (geometry : NativeIntegerAddQueryGeometry p entries) (index : Nat) (inside : index < entries.length) (query : Int) :
    nativeSetAddPrefix heap p.dummy p.object p.table index query p.queryPointer p.hash p.queryPointer = heap p.queryPointer := by
  have member : NativeWordMember (nativeReferenceCountBuffer p.queryPointer) p.queryPointer := by
    simpa only [nativeReferenceCountBuffer, nativeWordAddress, Nat.mul_zero, Nat.add_zero] using nativeWordAddress_member (nativeReferenceCountBuffer p.queryPointer) 0 (by change 0 < 1; decide)
  have headerSeparate : NativeWordBuffersDisjoint (nativeSetHeaderBuffer p.object) (nativeReferenceCountBuffer p.queryPointer) := by
    change p.object + 64 ≤ p.queryPointer ∨ p.queryPointer + 8 ≤ p.object
    exact (geometry.header).symm
  have tableSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer p.table entries.length) (nativeReferenceCountBuffer p.queryPointer) := by
    have table := geometry.table
    change p.queryPointer + 8 ≤ p.table ∨ p.table + 16 * entries.length ≤ p.queryPointer at table
    change p.table + 8 * (2 * entries.length) ≤ p.queryPointer ∨ p.queryPointer + 8 ≤ p.table
    omega
  unfold nativeSetAddPrefix
  rw [nativeSetStoreEntry_frame _ p.dummy p.table entries.length index _ inside (nativeReferenceCountBuffer p.queryPointer) tableSeparate p.queryPointer member]
  exact nativeSetAddCounters_frame heap p.object (nativeReferenceCountBuffer p.queryPointer) headerSeparate p.queryPointer member

theorem nativeIntegerAddQueryProbeRun_virgin_retained (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries) (geometry : NativeIntegerAddQueryGeometry p state.array.entries) (count : Nat)
    (queryOwned : NativeWordOwns allocations (nativeReferenceCountBuffer p.queryPointer))
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state)
    (storage : NativeSetStorage allocations p.object p.table state.array.entries.length)
    {answer : Nat × Bool} {positions : List Nat} {rounds comparisons : Nat} {events : List NativeAtomicByteEvent}
    (run : NativeIntegerAddQueryProbeRun allocations heap p state.array.entries count answer positions rounds comparisons events)
    (missing : answer.2 = false) :
    ∃ after,
      nativeAlignedByteWordHeap after = nativeSetAddPrefix (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.dummy p.object p.table answer.1 (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash ∧
      NativeAtomicByteRun allocations heap
        (events ++ (nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table state.array.entries.length answer.1 p.queryPointer p.hash).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) allocations after ∧
      nativeAlignedByteWordHeap after p.queryPointer = some (count + 1) ∧
      (events ++ (nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table state.array.entries.length answer.1 p.queryPointer p.hash).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))).length ≤ 9 + rounds + nativeIntegerProbePositionsWeight p state.array.entries positions := by
  obtain ⟨after, matching, memory, bound⟩ := nativeIntegerAddQueryProbeRun_virgin_prefix allocations valid heap p state fields geometry count represented storage run missing
  have source := nativeIntegerAddQueryProbeRun_spec allocations heap p state.array.entries count fields.common.queryFields run
  have inside := sourceSetProbeRun_answer_inside state.array.entries p.tableBits fields.capacity _ p.queryPointer p.hash (nativeIntegerProbeHashWord p) source
  have retained := nativeIntegerAddQueryProbeRun_retained_count allocations heap p state.array.entries count run
  have aligned := (nativeWordOwns_valid allocations valid (nativeReferenceCountBuffer p.queryPointer) queryOwned).2.1
  refine ⟨after, matching, memory, ?_, bound⟩
  rw [matching, nativeIntegerAddVirginHeap_query_frame _ p state.array.entries geometry answer.1 inside _, nativeAlignedByteWordHeap_at _ p.queryPointer aligned]
  exact retained.1


theorem nativePinnedIntegerAddQueryTerminals_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries) (geometry : NativeIntegerAddQueryGeometry p state.array.entries)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state)
    (storage : NativeSetStorage allocations p.object p.table state.array.entries.length)
    (countMatch : SourceSetStoredMatches state) (allocation : SourceSetArrayAllocationValid 16 state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries)) (signed : p.tableBits ≤ 63) (count : Nat)
    (queryRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeReferenceCountBuffer p.queryPointer) 0 count)
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63) :
    ∃ answer positions rounds comparisons events,
      NativeIntegerAddQueryProbeRun allocations heap p state.array.entries count answer positions rounds comparisons events ∧
      rounds ≤ 13 + state.array.entries.length ∧ positions.length ≤ 10 * (13 + state.array.entries.length) ∧ comparisons ≤ positions.length ∧
      state.metadata.used + 1 < 2 ^ 63 ∧ state.metadata.filled + 1 < 2 ^ 63 ∧
      (answer.2 = true → ∃ suffix,
        NativeByteCountRun allocations (nativeIntegerAddHeldHeap heap p count) p.queryPointer 8 false (count + 1) heap suffix ∧
        NativeReferenceCountRun allocations (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.queryPointer false (count + 1) (nativeAlignedByteWordHeap heap) false
          [.read (nativeReferenceCountBuffer p.queryPointer) 0 (count + 1), .write (.store (nativeReferenceCountBuffer p.queryPointer) 0 count)] ∧
        NativeAtomicByteRun allocations heap (events ++ suffix.map nativeAtomicScalarEvent) allocations heap ∧
        (events ++ suffix.map nativeAtomicScalarEvent).length ≤ 5 + rounds + nativeIntegerProbePositionsWeight p state.array.entries positions) ∧
      (answer.2 = false → ∃ after,
        nativeAlignedByteWordHeap after = nativeSetAddPrefix (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.dummy p.object p.table answer.1 (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash ∧
        NativeAtomicByteRun allocations heap (events ++ (nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table state.array.entries.length answer.1 p.queryPointer p.hash).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) allocations after ∧
        nativeAlignedByteWordHeap after p.queryPointer = some (count + 1) ∧
        (events ++ (nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table state.array.entries.length answer.1 p.queryPointer p.hash).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))).length ≤ 9 + rounds + nativeIntegerProbePositionsWeight p state.array.entries positions) := by
  have counters := nativeSetStored_counter_bounds 16 (by decide) state countMatch allocation metadata
  obtain ⟨answer, positions, rounds, comparisons, events, run, memory, payloadBound, bounds⟩ := nativeIntegerAddQueryProbeRun_exists allocations valid heap heapValid p state.array.entries fields geometry signed metadata.2.1 count queryRead positive bounded
  refine ⟨answer, positions, rounds, comparisons, events, run, bounds.1, bounds.2.1, bounds.2.2, counters.2.1, counters.2.2, ?_, ?_⟩
  · intro found
    obtain ⟨suffix, release, packet, bound⟩ := nativeIntegerAddQueryProbeRun_existing_return allocations valid heap heapValid p state.array.entries count run found
    exact ⟨suffix, release, nativeIntegerAddQueryProbeRun_existing_reference allocations valid heap heapValid p state.array.entries count queryRead.owned run found, packet, bound⟩
  · intro missing
    exact nativeIntegerAddQueryProbeRun_virgin_retained allocations valid heap p state fields geometry count queryRead.owned represented storage run missing

end LNF.Reducible
