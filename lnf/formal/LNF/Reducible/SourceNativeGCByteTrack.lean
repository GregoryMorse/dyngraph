module

public import LNF.Reducible.SourceNativeGCTrackReady

public section

/-! Actual current context reads and GC tracking follow the SAME false-guard
byte acquisition. NULL/TRUE stop without context/link suffixes. Interpreter
GC offset, current-tstate/GIL and installed layout binding remain explicit
scope; no embedded generation head or final tail certificate is substituted.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeGCIteratorTrackOutcome where
  | allocationError
  | collectorHandoff (iterator : Nat)
  | tracked (iterator : Nat)

inductive NativeGCIteratorByteTrackRun (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (object used count type tstate interpGCOffset : Nat) :
    NativeSetRegistry V → NativeByteHeap → NativeGCIteratorTrackOutcome → NativeSetRegistry V → NativeByteHeap → List NativeByteMemoryEvent → Prop where
  | error {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {events : List NativeByteMemoryEvent} :
      NativeGCIteratorByteAcquireRun malloc addresses values object used count type registry heap .allocationError after afterHeap events →
      NativeGCIteratorByteTrackRun malloc addresses values object used count type tstate interpGCOffset registry heap .allocationError after afterHeap events
  | collector {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {iterator : Nat} {events : List NativeByteMemoryEvent} :
      NativeGCIteratorByteAcquireRun malloc addresses values object used count type registry heap (.collectorHandoff iterator) after afterHeap events →
      NativeGCIteratorByteTrackRun malloc addresses values object used count type tstate interpGCOffset registry heap (.collectorHandoff iterator) after afterHeap events
  | track {registry acquired : NativeSetRegistry V} {heap acquiredHeap afterHeap : NativeByteHeap} {iterator gcState head : Nat}
      {acquireEvents : List NativeByteMemoryEvent} {contextEvents trackEvents : List NativeOwnedMemoryEvent} :
      NativeGCIteratorByteAcquireRun malloc addresses values object used count type registry heap (.fieldsInitialized iterator) acquired acquiredHeap acquireEvents →
      NativeGCTrackContextRun acquired.allocations acquired.heap tstate interpGCOffset gcState head contextEvents →
      addresses = nativeGCControlAddresses gcState (tstate + 88) →
      NativeGCTrackRun acquired.allocations acquired.heap (iterator - 16) head (nativeAlignedByteWordHeap afterHeap) trackEvents →
      NativeOwnedByteRun acquired.allocations (nativeScalarWordTraceBytes trackEvents) acquiredHeap afterHeap →
      NativeGCIteratorByteTrackRun malloc addresses values object used count type tstate interpGCOffset registry heap (.tracked iterator)
        (nativeSetIteratorAfterRegistry acquired (nativeAlignedByteWordHeap afterHeap)) afterHeap
        (acquireEvents ++ nativeScalarWordTraceBytes contextEvents ++ nativeScalarWordTraceBytes trackEvents)

theorem nativeGCIteratorByteTrackRun_from_initialized (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (protectedCount : NativeGCCountClientProtected scratch registry addresses)
    (countOwned : NativeByteOwns registry.allocations ⟨addresses.count, 4⟩)
    (object table count type : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (tstate interpGCOffset interpreter head last : Nat)
    (binding : addresses = nativeGCControlAddresses (interpreter + interpGCOffset) (tstate + 88))
    (interpreterRead : NativeOwnedWordRead registry.allocations registry.heap (nativeThreadInterpreterBuffer tstate) 0 interpreter)
    (generationRead : NativeOwnedWordRead registry.allocations registry.heap (nativeGCGeneration0PointerBuffer (interpreter + interpGCOffset)) 0 head)
    (headRead : NativeOwnedWordRead registry.allocations registry.heap (nativeGCPrefixBuffer head) 1 last)
    (lastOwned : NativeWordOwns registry.allocations (nativeGCPrefixBuffer last))
    (neighbors : NativeGCTrackNeighborsProtected scratch registry head)
    (countInterpreterSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨tstate + 16, 8⟩)
    (referenceInterpreterSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) (nativeThreadInterpreterBuffer tstate))
    (countGenerationSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨interpreter + interpGCOffset + 96, 8⟩)
    (referenceGenerationSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) (nativeGCGeneration0PointerBuffer (interpreter + interpGCOffset)))
    (countHeadSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨head, 16⟩)
    {acquired : NativeSetRegistry V} {acquiredHeap : NativeByteHeap} {iterator : Nat} {acquireEvents : List NativeByteMemoryEvent}
    (acquire : NativeGCIteratorByteAcquireRun malloc addresses values object state.metadata.used count type registry heap (.fieldsInitialized iterator) acquired acquiredHeap acquireEvents) :
    ∃ after afterHeap events, NativeGCIteratorByteTrackRun malloc addresses values object state.metadata.used count type tstate interpGCOffset
      registry heap (.tracked iterator) after afterHeap events := by
  have post := nativeGCIteratorByteAcquireRun_post dummy objectValue scratch hash registry graph ready heap valid malloc addresses values protectedCount object table count type state present acquire
  obtain ⟨gcBase, sameIterator, live, words, iteratorOwned, protectedGC⟩ := nativeGCIteratorByteAcquireRun_initialized_gc dummy objectValue scratch hash registry graph ready malloc addresses values countOwned object table count type state present acquire
  obtain ⟨freshBase, sameFresh, fresh, allocations⟩ := nativeGCIteratorByteAcquireRun_initialized_fresh malloc addresses values object state.metadata.used count type acquire
  have sameBase : freshBase = gcBase := by unfold nativeGCObjectAddress at sameIterator sameFresh; omega
  subst freshBase
  have interpreterNow := nativeGCIteratorByteAcquireRun_initialized_read malloc addresses values object state.metadata.used count type acquire _ 0 interpreter interpreterRead countInterpreterSeparate referenceInterpreterSeparate
  have generationNow := nativeGCIteratorByteAcquireRun_initialized_read malloc addresses values object state.metadata.used count type acquire _ 0 head generationRead countGenerationSeparate referenceGenerationSeparate
  have referenceHeadSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object) (nativeWordSubview_refl _)
    (neighbors object table state present).1.1
  have headNow := nativeGCIteratorByteAcquireRun_initialized_read malloc addresses values object state.metadata.used count type acquire _ 1 last headRead countHeadSeparate referenceHeadSeparate
  have lastNow : NativeWordOwns acquired.allocations (nativeGCPrefixBuffer last) := by
    rw [allocations]
    exact nativeWordOwns_cons registry.allocations _ _ lastOwned
  have prefixOwned := nativeWordOwns_subview acquired.allocations _ _
    (show NativeWordOwns acquired.allocations (nativeGCAllocationBuffer gcBase 6) from ⟨_, live, nativeWordSubview_refl _⟩) (nativeGCPrefixBuffer_allocation_subview gcBase 6)
  have lastSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeGCPrefixBuffer_allocation_subview gcBase 6)
    (nativeGCIteratorFresh_view registry.allocations gcBase fresh _ lastOwned).symm
  have lastValid := nativeWordOwns_valid registry.allocations ready.allocations _ lastOwned
  have lastAligned : last % 4 = 0 := by have aligned := lastValid.2.1; change last % 8 = 0 at aligned; omega
  have context : NativeGCTrackContextRun acquired.allocations acquired.heap tstate interpGCOffset (interpreter + interpGCOffset) head
      [.read (nativeThreadInterpreterBuffer tstate) 0 interpreter, .read (nativeGCGeneration0PointerBuffer (interpreter + interpGCOffset)) 0 head] :=
    .resolve interpreter head interpreterNow generationNow
  have track := nativeGCTrackRun_exists acquired.allocations acquired.heap gcBase head last 0 prefixOwned headNow.owned lastNow words.1 words.2 headNow.observed (by decide) lastAligned lastSeparate
  have byteTrack : NativeGCTrackRun acquired.allocations (nativeAlignedByteWordHeap acquiredHeap) gcBase head
      (nativeGCTrackHeap acquired.heap gcBase head last 0) (nativeGCTrackEvents gcBase head last 0) := by rw [← post.2.1]; exact track
  obtain ⟨afterHeap, matching, actual, length⟩ := nativeGCTrackRun_byte acquired.allocations post.1.allocations acquiredHeap gcBase head byteTrack
  have fromObject : iterator - 16 = gcBase := by rw [sameIterator]; exact nativeGCObjectAddress_prefix gcBase
  exact ⟨_, afterHeap, _, .track acquire context binding (by rw [fromObject, matching]; exact track) actual⟩

theorem nativeGCIteratorByteTrackRun_exists (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (heap : NativeByteHeap) (matching : registry.heap = nativeAlignedByteWordHeap heap) (valid : NativeByteHeapValid heap)
    (malloc : NativeSetRegistry V → Nat → Option Nat) (provenance : NativeGCIteratorMallocProvenance malloc)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (fields : NativeGCControlFields registry.allocations heap addresses values)
    (separate : NativeGCCountSeparated addresses) (bounded : values.count + 1 < 2 ^ 31)
    (protectedCount : NativeGCCountClientProtected scratch registry addresses)
    (object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (count : Nat) (observed : registry.heap object = some count) (positive : 0 < count) (incrementBound : count + 1 < 2 ^ 63)
    (type flags : Nat) (typeOwned : NativeWordOwns registry.allocations (nativeTypePrefixBuffer type))
    (flagsWord : registry.heap (type + 168) = some flags) (staticType : flags &&& (2 ^ 9) = 0)
    (countTypeSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨type, 176⟩)
    (tstate interpGCOffset interpreter head last : Nat)
    (binding : addresses = nativeGCControlAddresses (interpreter + interpGCOffset) (tstate + 88))
    (interpreterRead : NativeOwnedWordRead registry.allocations registry.heap (nativeThreadInterpreterBuffer tstate) 0 interpreter)
    (generationRead : NativeOwnedWordRead registry.allocations registry.heap (nativeGCGeneration0PointerBuffer (interpreter + interpGCOffset)) 0 head)
    (headRead : NativeOwnedWordRead registry.allocations registry.heap (nativeGCPrefixBuffer head) 1 last)
    (lastOwned : NativeWordOwns registry.allocations (nativeGCPrefixBuffer last))
    (neighbors : NativeGCTrackNeighborsProtected scratch registry head)
    (countInterpreterSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨tstate + 16, 8⟩)
    (referenceInterpreterSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) (nativeThreadInterpreterBuffer tstate))
    (countGenerationSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨interpreter + interpGCOffset + 96, 8⟩)
    (referenceGenerationSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) (nativeGCGeneration0PointerBuffer (interpreter + interpGCOffset)))
    (countHeadSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨head, 16⟩) :
    ∃ outcome after afterHeap events, NativeGCIteratorByteTrackRun malloc addresses values object state.metadata.used count type tstate interpGCOffset
      registry heap outcome after afterHeap events := by
  obtain ⟨outcome, acquired, acquiredHeap, acquireEvents, acquire⟩ := nativeGCIteratorByteAcquireRun_exists dummy objectValue scratch hash registry graph ready heap matching valid
    malloc provenance addresses values fields separate bounded protectedCount object table state present count observed positive incrementBound type flags typeOwned flagsWord staticType countTypeSeparate
  cases outcome with
  | allocationError => exact ⟨_, _, _, _, .error acquire⟩
  | collectorHandoff iterator => exact ⟨_, _, _, _, .collector acquire⟩
  | fieldsInitialized iterator =>
    obtain ⟨after, afterHeap, events, run⟩ := nativeGCIteratorByteTrackRun_from_initialized dummy objectValue scratch hash registry graph ready heap valid malloc addresses values protectedCount fields.count.owned
      object table count type state present tstate interpGCOffset interpreter head last binding interpreterRead generationRead headRead lastOwned neighbors countInterpreterSeparate referenceInterpreterSeparate
      countGenerationSeparate referenceGenerationSeparate countHeadSeparate acquire
    exact ⟨_, after, afterHeap, events, run⟩

theorem nativeGCIteratorByteTrackRun_prefix (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (protectedCount : NativeGCCountClientProtected scratch registry addresses)
    (object table count type tstate interpGCOffset : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    {outcome : NativeGCIteratorTrackOutcome} {after : NativeSetRegistry V} {afterHeap : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorByteTrackRun malloc addresses values object state.metadata.used count type tstate interpGCOffset registry heap outcome after afterHeap events) :
    after.heap = nativeAlignedByteWordHeap afterHeap ∧ after.records = registry.records ∧ events.length ≤ 29 := by
  cases run with
  | error acquire | collector acquire =>
    have post := nativeGCIteratorByteAcquireRun_post dummy objectValue scratch hash registry graph ready heap valid malloc addresses values protectedCount object table count type state present acquire
    exact ⟨post.2.1, post.2.2.1, by omega⟩
  | track acquire context binding track actual =>
    have post := nativeGCIteratorByteAcquireRun_post dummy objectValue scratch hash registry graph ready heap valid malloc addresses values protectedCount object table count type state present acquire
    have byteContext := nativeGCTrackContextRun_byte _ post.1.allocations _ tstate interpGCOffset _ _ (by rw [← post.2.1]; exact context)
    have trackMemory := nativeGCTrackRun_memory _ _ _ _ track
    have trackScalar := nativeGCTrackRun_scalar _ _ _ _ track
    have trackLength := (nativeScalarWordTraceBytes_length _ trackScalar).trans trackMemory.2
    exact ⟨rfl, post.2.2.1, by simp only [List.length_append]; omega⟩

theorem nativeGCIteratorByteTrackRun_memory (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (protectedCount : NativeGCCountClientProtected scratch registry addresses)
    (object table count type tstate interpGCOffset : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    {after : NativeSetRegistry V} {afterHeap : NativeByteHeap} {iterator : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorByteTrackRun malloc addresses values object state.metadata.used count type tstate interpGCOffset registry heap (.tracked iterator) after afterHeap events) :
    ∃ owner allocatedHeap, NativeByteAllocateStep registry.allocations heap owner after.allocations allocatedHeap ∧
      NativeOwnedByteRun after.allocations events allocatedHeap afterHeap := by
  cases run with
  | track acquire context binding track actual =>
    have post := nativeGCIteratorByteAcquireRun_post dummy objectValue scratch hash registry graph ready heap valid malloc addresses values protectedCount object table count type state present acquire
    have byteContext := nativeGCTrackContextRun_byte _ post.1.allocations _ tstate interpGCOffset _ _ (by rw [← post.2.1]; exact context)
    obtain ⟨owner, allocatedHeap, allocated, acquired⟩ := nativeGCIteratorByteAcquireRun_initialized_memory malloc addresses values object state.metadata.used count type acquire
    exact ⟨owner, allocatedHeap, allocated, nativeOwnedByteRun_append _ (nativeOwnedByteRun_append _ acquired byteContext.1) actual⟩

end LNF.Reducible
