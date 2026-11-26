module

public import LNF.Reducible.SourceNativeSetResizeByteDriver
public import LNF.Reducible.SourceNativePinnedIntegerAddGuard
import LNF.Reducible.SourceSetResizeEntryOrigin

public section

/-! SAME acquired query/unused mutation reaches computed byte resize and
original-table retirement. Current integer decoding is retained through all
five supported choices. Initial live payload ranges are ordinary physical
inputs; no complete probe/mutation/resize or post-output frame is supplied
to the final ordinary existence theorem. NoMemory construction remains open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerAddResizeGeometry (allocations : List NativeWordBuffer) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch : Nat) : Prop where
  query : NativeWordOwns allocations (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)) ∧
    NativeWordBuffersDisjoint (nativeSetObjectBuffer p.object) (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)) ∧
    NativeWordBuffersDisjoint (nativeSetTableBuffer p.table entries.length) (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)) ∧
    NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer))
  keys : ∀ slot, slot < entries.length → ∀ value pointer hash, sourceSetProbeArray entries slot = .active value pointer hash →
    NativeWordOwns allocations (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
    NativeWordBuffersDisjoint (nativeSetObjectBuffer p.object) (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
    NativeWordBuffersDisjoint (nativeSetTableBuffer p.table entries.length) (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
    NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) (nativeLongPayloadBuffer pointer (p.sizes pointer))

theorem nativeLongPayloadBuffer_field_separate (written : NativeWordBuffer) (object : Nat) (size : Int)
    (separate : NativeWordBuffersDisjoint written (nativeLongPayloadBuffer object size)) :
    NativeByteBuffersDisjoint ⟨written.base, 8 * written.words⟩ ⟨object + 16, 8 + 4 * size.natAbs⟩ := by
  have extent := nativeLongPayloadBuffer_extent object size
  have full : NativeByteBuffersDisjoint ⟨(nativeLongPayloadBuffer object size).base, 8 * (nativeLongPayloadBuffer object size).words⟩ ⟨written.base, 8 * written.words⟩ := separate.symm
  exact (nativeByteBuffersDisjoint_subrange _ _ (object + 16) (8 + 4 * size.natAbs) full
    (by change object ≤ object + 16; omega) (by dsimp only; omega)).symm

theorem nativeIntegerAddResizeGeometry_mutation (allocations : List NativeWordBuffer) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch : Nat) (geometry : NativeIntegerAddResizeGeometry allocations p entries scratch) :
    NativeIntegerAddMutationGeometry p entries := by
  have header (pointer : Nat) (separate : NativeWordBuffersDisjoint (nativeSetObjectBuffer p.object) (nativeLongPayloadBuffer pointer (p.sizes pointer))) :
      NativeByteBuffersDisjoint ⟨p.object, 64⟩ ⟨pointer + 16, 8 + 4 * (p.sizes pointer).natAbs⟩ := by
    have full := nativeLongPayloadBuffer_field_separate _ pointer (p.sizes pointer) separate
    exact nativeByteBuffersDisjoint_subrange _ _ p.object 64 full (by change p.object ≤ p.object; omega) (by change p.object + 64 ≤ p.object + 200; omega)
  have table (pointer : Nat) (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer p.table entries.length) (nativeLongPayloadBuffer pointer (p.sizes pointer))) :
      NativeByteBuffersDisjoint ⟨p.table, 16 * entries.length⟩ ⟨pointer + 16, 8 + 4 * (p.sizes pointer).natAbs⟩ := by
    have full := nativeLongPayloadBuffer_field_separate _ pointer (p.sizes pointer) separate
    change p.table + 8 * (2 * entries.length) ≤ pointer + 16 ∨ pointer + 16 + (8 + 4 * (p.sizes pointer).natAbs) ≤ p.table at full
    change p.table + 16 * entries.length ≤ pointer + 16 ∨ pointer + 16 + (8 + 4 * (p.sizes pointer).natAbs) ≤ p.table
    omega
  exact ⟨header _ geometry.query.2.1, table _ geometry.query.2.2.1, by
    intro slot inside value pointer hash active
    have key := geometry.keys slot inside value pointer hash active
    exact ⟨header pointer key.2.1, table pointer key.2.2.1⟩⟩

theorem nativeSetResizeDriverPost_active_origin (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat)
    (objectValue : Nat → Int) (object original minimum : Nat) (malloc : Nat → Option Nat) (state : SourceSetStoredState Int)
    (choice : NativeSetResizeChoice) (result : NativeSetResizeDriverResult Int)
    (post : NativeSetResizeDriverPost allocations heap dummy objectValue object original minimum malloc state choice result)
    (slot : Nat) (inside : slot < result.state.array.entries.length) (value : Int) (pointer : Nat) (hash : Int)
    (active : sourceSetProbeArray result.state.array.entries slot = .active value pointer hash) :
    ∃ oldSlot, oldSlot < state.array.entries.length ∧ sourceSetProbeArray state.array.entries oldSlot = .active value pointer hash := by
  have present : PythonSetProbeEntry.active value pointer hash ∈ result.state.array.entries := by
    rw [← active]; exact sourceSetProbeArray_inside_mem _ slot inside
  have origin : PythonSetProbeEntry.active value pointer hash ∈ state.array.entries := by
    by_cases error : choice = .memoryError
    · have failure := post.2.2.2.2.2.2.2.2.1 error
      rw [failure.2.2.2.2.2.1] at present
      exact present
    · exact sourceSetResizeRun_active_origin minimum state.array.embedded nativeSetHashWord64
        (post.2.2.2.2.2.2.1 error) value pointer hash present
  exact sourceSetProbeEntry_mem_index state.array.entries _ origin

structure NativePinnedIntegerAddResizeCurrentPost (allocations : List NativeWordBuffer) (heap prefixHeap after : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (count index scratch : Nat) (malloc : Nat → Option Nat)
    (choice : NativeSetResizeChoice) (result : NativeSetResizeDriverResult Int) (events : List NativeByteLibraryLifetimeEvent) : Prop where
  selected : nativeSetResizeChoice (nativeAlignedByteWordHeap prefixHeap) p.object (sourceSetStoredMinimum state) malloc = some choice
  path : NativeSetResizeFootprintPath p.object p.table state.array.entries.length scratch (sourceSetStoredMinimum state) malloc choice
    allocations (nativeAlignedByteWordHeap prefixHeap) result.allocations result.heap
  wordPost : NativeSetResizeDriverPost allocations (nativeAlignedByteWordHeap prefixHeap) p.dummy (nativeLongDecodedValue prefixHeap)
    p.object p.table (sourceSetStoredMinimum state) malloc
    (sourceSetStoredAdded state (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash index) choice result
  ready : NativeSetCallReady result.allocations p.object result.destination result.state.array.entries.length scratch
  matching : nativeAlignedByteWordHeap after = result.heap
  bytePacket : NativeByteLibraryLifetimeRun allocations prefixHeap events result.allocations after
  byteValid : NativeByteHeapValid after
  represented : NativeSetStoredWords (nativeAlignedByteWordHeap after) p.dummy (nativeLongDecodedValue after) p.object result.destination result.state
  queryFields : NativeLongFields result.allocations after p.queryPointer (p.sizes p.queryPointer) (p.digits p.queryPointer)
  queryValue : nativeLongDecodedValue after p.queryPointer = nativeLongDecodedValue heap p.queryPointer
  queryCount : nativeAlignedByteWordHeap after p.queryPointer = some (count + 1)
  queryOwned : NativeWordOwns result.allocations (nativeReferenceCountBuffer p.queryPointer)

theorem nativeIntegerAddVirginResize_current (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap prefixHeap : NativeByteHeap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (count index scratch : Nat)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries) (queryGeometry : NativeIntegerAddQueryGeometry p state.array.entries)
    (geometry : NativeIntegerAddResizeGeometry allocations p state.array.entries scratch)
    (prefixPost : NativeIntegerAddVirginCurrentPost allocations heap prefixHeap p state count index) (inside : index < state.array.entries.length)
    (dummyPositive : 0 < p.dummy) (dummyBound : p.dummy < 2 ^ 64)
    (signed : sourceSetStoredMinimum state < 2 ^ 63) (malloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance allocations malloc)
    (ready : NativeSetCallReady allocations p.object p.table state.array.entries.length scratch) :
    ∃ choice result after events, NativePinnedIntegerAddResizeCurrentPost allocations heap prefixHeap after p state count index scratch malloc choice result events := by
  let written := sourceSetStoredAdded state (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash index
  have length : written.array.entries.length = state.array.entries.length := sourceSetProbeWrite_length _ _ _
  have readyWritten : NativeSetCallReady allocations p.object p.table written.array.entries.length scratch := by rw [length]; exact ready
  have request : written.metadata.used ≤ sourceSetStoredMinimum state := (pythonSetAddMinimum_bounds (state.metadata.used + 1)).1
  obtain ⟨choice, result, after, events, selected, path, post, afterReady, matching, packet, afterValid, frames, integerFrames⟩ :=
    nativeSetResizeDriver_byte_fields_exists allocations valid prefixHeap prefixPost.byteValid p.dummy
      dummyPositive dummyBound
      (nativeLongDecodedValue prefixHeap) p.object p.table scratch (sourceSetStoredMinimum state) signed malloc provenance written
      prefixPost.represented prefixPost.storage prefixPost.allocation prefixPost.counts request readyWritten
  have mutationGeometry := nativeIntegerAddResizeGeometry_mutation allocations p state.array.entries scratch geometry
  have originalCurrent := nativeIntegerAddVirgin_current_fields allocations heap prefixHeap p state.array.entries fields queryGeometry mutationGeometry count index inside prefixPost.writes
  have keyProfile (slot : Nat) (slotInside : slot < written.array.entries.length) (value : Int) (pointer : Nat) (hash : Int)
      (active : sourceSetProbeArray written.array.entries slot = .active value pointer hash) :
      NativeLongFields allocations prefixHeap pointer (p.sizes pointer) (p.digits pointer) ∧
        NativeWordOwns allocations (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
        NativeWordBuffersDisjoint (nativeSetObjectBuffer p.object) (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
        NativeWordBuffersDisjoint (nativeSetTableBuffer p.table written.array.entries.length) (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
        NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) (nativeLongPayloadBuffer pointer (p.sizes pointer)) := by
    rw [length]
    rw [length] at slotInside
    change sourceSetProbeArray (sourceSetProbeWrite state.array.entries index (.active (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash)) slot = .active value pointer hash at active
    by_cases same : index = slot
    · subst slot
      rw [sourceSetProbeWrite_self _ _ _ inside] at active
      cases active
      exact ⟨prefixPost.queryFields, geometry.query⟩
    · rw [sourceSetProbeWrite_other _ _ _ _ same] at active
      exact ⟨originalCurrent.2 slot slotInside value pointer hash active, geometry.keys slot slotInside value pointer hash active⟩
  have currentStored := nativeIntegerStored_value_change result.heap p.dummy (nativeLongDecodedValue prefixHeap) (nativeLongDecodedValue after)
    p.object result.destination result.state post.2.2.1 (by
      intro slot slotInside value pointer hash active
      obtain ⟨oldSlot, oldInside, oldActive⟩ := nativeSetResizeDriverPost_active_origin allocations (nativeAlignedByteWordHeap prefixHeap) p.dummy
        (nativeLongDecodedValue prefixHeap) p.object p.table _ malloc written choice result post slot slotInside value pointer hash active
      have key := keyProfile oldSlot oldInside value pointer hash oldActive
      have current := integerFrames pointer (p.sizes pointer) (p.digits pointer) key.1 key.2.1 key.2.2.1 key.2.2.2.1 key.2.2.2.2
      obtain ⟨rawPointer, cached, keyRead, hashRead, decoded⟩ := nativeSetTableWords_read_entry allocations (nativeAlignedByteWordHeap prefixHeap) p.dummy
        (nativeLongDecodedValue prefixHeap) p.table written.array.entries prefixPost.represented.2.2.2.2.1 prefixPost.storage.2.1 oldSlot oldInside
      rw [oldActive] at decoded
      exact current.2.2.trans (nativeIntegerEntryDecode_active_value p.dummy rawPointer cached (nativeLongDecodedValue prefixHeap) value pointer hash decoded))
  have queryFinal := integerFrames p.queryPointer _ _ prefixPost.queryFields geometry.query.1 geometry.query.2.1
    (by rw [length]; exact geometry.query.2.2.1) geometry.query.2.2.2
  have queryFrames := frames (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)) geometry.query.1
    (by change 0 < 3 + ((p.sizes p.queryPointer).natAbs + 1) / 2; omega) geometry.query.2.1
    (by rw [length]; exact geometry.query.2.2.1) geometry.query.2.2.2
  have counterSubview : NativeWordSubview (nativeReferenceCountBuffer p.queryPointer) (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)) :=
    ⟨0, by simp [nativeReferenceCountBuffer, nativeLongPayloadBuffer], by change 0 + 1 ≤ 3 + ((p.sizes p.queryPointer).natAbs + 1) / 2; omega⟩
  have aligned := (nativeWordOwns_valid allocations valid (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)) geometry.query.1).2.1
  change p.queryPointer % 8 = 0 at aligned
  have counterSame : nativeByteLoadLE after p.queryPointer 8 = nativeByteLoadLE prefixHeap p.queryPointer 8 := by
    apply nativeByteLoadLE_frame
    intro byte lower upper
    exact queryFrames.2 byte ⟨lower, by change byte < p.queryPointer + 8 * (3 + ((p.sizes p.queryPointer).natAbs + 1) / 2); omega⟩
  refine ⟨choice, result, after, events, ⟨selected, ?_, post, afterReady, matching, packet, afterValid, ?_, queryFinal.1,
    queryFinal.2.2.trans prefixPost.queryValue, ?_, nativeWordOwns_subview result.allocations _ _ queryFrames.1 counterSubview⟩⟩
  · rw [length] at path; exact path
  · rw [matching]; exact currentStored
  · rw [nativeAlignedByteWordHeap_at after p.queryPointer aligned, counterSame, ← nativeAlignedByteWordHeap_at prefixHeap p.queryPointer aligned]
    exact prefixPost.retained

theorem nativePinnedIntegerAddCurrentResize_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (scratch : Nat)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries) (queryGeometry : NativeIntegerAddQueryGeometry p state.array.entries)
    (geometry : NativeIntegerAddResizeGeometry allocations p state.array.entries scratch)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state)
    (storage : NativeSetStorage allocations p.object p.table state.array.entries.length)
    (countMatch : SourceSetStoredMatches state) (allocation : SourceSetArrayAllocationValid 16 state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries)) (signed : p.tableBits ≤ 63)
    (dummyPositive : 0 < p.dummy) (dummyBound : p.dummy < 2 ^ 64) (queryNotDummy : p.queryPointer ≠ p.dummy) (count : Nat)
    (queryRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeReferenceCountBuffer p.queryPointer) 0 count)
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (malloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance allocations malloc)
    (ready : NativeSetCallReady allocations p.object p.table state.array.entries.length scratch) :
    ∃ answer positions rounds comparisons events,
      NativeIntegerAddQueryProbeRun allocations heap p state.array.entries count answer positions rounds comparisons events ∧
      rounds ≤ 13 + state.array.entries.length ∧ positions.length ≤ 10 * (13 + state.array.entries.length) ∧ comparisons ≤ positions.length ∧
      (answer.2 = true → ∃ suffix,
        NativeByteCountRun allocations (nativeIntegerAddHeldHeap heap p count) p.queryPointer 8 false (count + 1) heap suffix ∧
        NativeAtomicByteRun allocations heap (events ++ suffix.map nativeAtomicScalarEvent) allocations heap ∧
        (events ++ suffix.map nativeAtomicScalarEvent).length ≤ 5 + rounds + nativeIntegerProbePositionsWeight p state.array.entries positions) ∧
      (answer.2 = false → ∃ prefixHeap minimum guardEvents,
        NativeIntegerAddVirginCurrentPost allocations heap prefixHeap p state count answer.1 ∧
        NativePinnedIntegerAddGuardRun allocations prefixHeap p minimum guardEvents ∧
        NativeAtomicByteRun allocations heap
          ((events ++ (nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table state.array.entries.length answer.1 p.queryPointer p.hash).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) ++ guardEvents) allocations prefixHeap ∧
        ((events ++ (nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table state.array.entries.length answer.1 p.queryPointer p.hash).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) ++ guardEvents).length ≤
          (if minimum.isSome then 12 else 10) + rounds + nativeIntegerProbePositionsWeight p state.array.entries positions ∧
        (minimum = none ↔ SourceSetStoredGuard state) ∧
        (minimum.isSome = true → minimum = some (sourceSetStoredMinimum state) ∧
          ∃ choice result after resizeEvents,
            NativePinnedIntegerAddResizeCurrentPost allocations heap prefixHeap after p state count answer.1 scratch malloc choice result resizeEvents ∧
            NativeAtomicByteRun allocations heap
              (((events ++ (nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table state.array.entries.length answer.1 p.queryPointer p.hash).map (fun event => NativeAtomicByteEvent.lifetime (.memory (nativeWordMemoryEventBytes event)))) ++ guardEvents) ++
                resizeEvents.map NativeAtomicByteEvent.lifetime) result.allocations after)) := by
  have mutationGeometry := nativeIntegerAddResizeGeometry_mutation allocations p state.array.entries scratch geometry
  obtain ⟨answer, positions, rounds, comparisons, events, probe, roundBound, positionBound, compareBound, existing, missing⟩ :=
    nativePinnedIntegerAddCurrentGuard_exists allocations valid heap heapValid p state fields queryGeometry mutationGeometry represented storage
      countMatch allocation metadata signed dummyPositive dummyBound queryNotDummy count queryRead positive bounded
  refine ⟨answer, positions, rounds, comparisons, events, probe, roundBound, positionBound, compareBound, existing, ?_⟩
  intro absent
  obtain ⟨prefixHeap, minimum, guardEvents, prefixPost, guardRun, prefixPacket, prefixBound, classification, minimumBound⟩ := missing absent
  refine ⟨prefixHeap, minimum, guardEvents, prefixPost, guardRun, prefixPacket, prefixBound, classification, ?_⟩
  intro grow
  have selectedMinimum := minimumBound grow
  have source := nativeIntegerAddQueryProbeRun_spec allocations heap p state.array.entries count fields.common.queryFields probe
  have inside := sourceSetProbeRun_answer_inside state.array.entries p.tableBits fields.capacity _ p.queryPointer p.hash (nativeIntegerProbeHashWord p) source
  obtain ⟨choice, result, after, resizeEvents, post⟩ := nativeIntegerAddVirginResize_current allocations valid heap prefixHeap p state count answer.1 scratch
    fields queryGeometry geometry prefixPost inside dummyPositive dummyBound selectedMinimum.2 malloc provenance ready
  exact ⟨selectedMinimum.1, choice, result, after, resizeEvents, post,
    nativeAtomicByteRun_append prefixPacket (nativeByteLibraryLifetimeRun_atomic post.bytePacket)⟩

end LNF.Reducible
