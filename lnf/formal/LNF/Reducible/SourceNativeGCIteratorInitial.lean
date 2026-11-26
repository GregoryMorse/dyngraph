module

public import LNF.Reducible.SourceNativeGCByteTrackPost

public section

/-! Ordinary INITIAL graph/client/control/type/context representation for
the existing GC creation proof. The record contains no completed execution,
final header/tail/frame/cost or desired output certificate. Grouping these
physical inputs lets later SAME source-row proofs use one current state. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure NativeGCIteratorInitial (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (object table : Nat) (state : SourceSetStoredState V) (count type : Nat)
    (malloc : NativeSetRegistry V → Nat → Option Nat) (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (tstate interpGCOffset : Nat) where
  heap : NativeByteHeap
  matching : registry.heap = nativeAlignedByteWordHeap heap
  byteValid : NativeByteHeapValid heap
  ready : NativeGraphClientReady dummy objectValue scratch hash registry graph
  present : registry.records object = some (table, state)
  observed : registry.heap object = some count
  positive : 0 < count
  incrementBound : count + 1 < 2 ^ 63
  flags : Nat
  typeOwned : NativeWordOwns registry.allocations (nativeTypePrefixBuffer type)
  flagsWord : registry.heap (type + 168) = some flags
  staticType : flags &&& (2 ^ 9) = 0
  provenance : NativeGCIteratorMallocProvenance malloc
  controlFields : NativeGCControlFields registry.allocations heap addresses values
  controlSeparate : NativeGCCountSeparated addresses
  generationBound : values.count + 1 < 2 ^ 31
  protectedCount : NativeGCCountClientProtected scratch registry addresses
  countTypeSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨type, 176⟩
  interpreter : Nat
  head : Nat
  last : Nat
  binding : addresses = nativeGCControlAddresses (interpreter + interpGCOffset) (tstate + 88)
  interpreterRead : NativeOwnedWordRead registry.allocations registry.heap (nativeThreadInterpreterBuffer tstate) 0 interpreter
  generationRead : NativeOwnedWordRead registry.allocations registry.heap (nativeGCGeneration0PointerBuffer (interpreter + interpGCOffset)) 0 head
  headRead : NativeOwnedWordRead registry.allocations registry.heap (nativeGCPrefixBuffer head) 1 last
  lastOwned : NativeWordOwns registry.allocations (nativeGCPrefixBuffer last)
  neighbors : NativeGCTrackNeighborsProtected scratch registry head
  countInterpreterSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨tstate + 16, 8⟩
  referenceInterpreterSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) (nativeThreadInterpreterBuffer tstate)
  countGenerationSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨interpreter + interpGCOffset + 96, 8⟩
  referenceGenerationSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) (nativeGCGeneration0PointerBuffer (interpreter + interpGCOffset))
  countHeadSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨head, 16⟩

variable {dummy : Nat} {objectValue : Nat → V} {scratch : Nat} {hash : V → Int}
variable {registry : NativeSetRegistry V} {graph : SourceGraphSetState V} {object table count type tstate interpGCOffset : Nat}
variable {state : SourceSetStoredState V} {malloc : NativeSetRegistry V → Nat → Option Nat}
variable {addresses : NativeGCControlAddresses} {values : NativeGCControlValues}

theorem nativeGCIteratorInitial_create
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type malloc addresses values tstate interpGCOffset) :
    ∃ outcome after afterHeap events, NativeGCIteratorByteTrackRun malloc addresses values object state.metadata.used count type tstate interpGCOffset
      registry initial.heap outcome after afterHeap events := by
  exact nativeGCIteratorByteTrackRun_exists dummy objectValue scratch hash registry graph initial.ready initial.heap initial.matching initial.byteValid
    malloc initial.provenance addresses values initial.controlFields initial.controlSeparate initial.generationBound initial.protectedCount
    object table state initial.present count initial.observed initial.positive initial.incrementBound type initial.flags initial.typeOwned initial.flagsWord initial.staticType initial.countTypeSeparate
    tstate interpGCOffset initial.interpreter initial.head initial.last initial.binding initial.interpreterRead initial.generationRead initial.headRead initial.lastOwned initial.neighbors
    initial.countInterpreterSeparate initial.referenceInterpreterSeparate initial.countGenerationSeparate initial.referenceGenerationSeparate initial.countHeadSeparate

theorem nativeGCIteratorInitial_tracked_post
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type malloc addresses values tstate interpGCOffset)
    {after : NativeSetRegistry V} {afterHeap : NativeByteHeap} {iterator : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorByteTrackRun malloc addresses values object state.metadata.used count type tstate interpGCOffset registry initial.heap (.tracked iterator) after afterHeap events) :
    NativeGraphClientReady dummy objectValue scratch hash after graph ∧
      NativeSetIteratorWords after.heap iterator (nativeSetIteratorInitialFields object state.metadata.used) ∧
      after.heap object = some (count + 1) ∧ NativeObjectHeaderWords after.heap iterator 1 type ∧
      ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ nativeGCAllocationBuffer gcBase 6 ∈ after.allocations ∧
        NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator) ∧ NativeGCIteratorProtected scratch after gcBase ∧
        after.heap gcBase = some initial.head ∧ 0 < initial.head := by
  exact nativeGCIteratorByteTrackRun_tracked_post dummy objectValue scratch hash registry graph initial.ready initial.heap initial.byteValid malloc addresses values initial.protectedCount
    initial.controlFields.count.owned object table count type state initial.present tstate interpGCOffset initial.interpreter initial.head initial.last initial.interpreterRead initial.generationRead
    initial.headRead initial.lastOwned initial.neighbors initial.countInterpreterSeparate initial.referenceInterpreterSeparate initial.countGenerationSeparate initial.referenceGenerationSeparate initial.countHeadSeparate run

theorem nativeGCIteratorInitial_prefix
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type malloc addresses values tstate interpGCOffset)
    {after : NativeSetRegistry V} {afterHeap : NativeByteHeap} {outcome : NativeGCIteratorTrackOutcome} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorByteTrackRun malloc addresses values object state.metadata.used count type tstate interpGCOffset registry initial.heap outcome after afterHeap events) :
    after.heap = nativeAlignedByteWordHeap afterHeap ∧ after.records = registry.records ∧ events.length ≤ 29 :=
  nativeGCIteratorByteTrackRun_prefix dummy objectValue scratch hash registry graph initial.ready initial.heap initial.byteValid malloc addresses values initial.protectedCount
    object table count type tstate interpGCOffset state initial.present run

theorem nativeGCIteratorInitial_ready
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type malloc addresses values tstate interpGCOffset)
    {after : NativeSetRegistry V} {afterHeap : NativeByteHeap} {outcome : NativeGCIteratorTrackOutcome} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorByteTrackRun malloc addresses values object state.metadata.used count type tstate interpGCOffset registry initial.heap outcome after afterHeap events) :
    NativeGraphClientReady dummy objectValue scratch hash after graph := by
  cases outcome with
  | allocationError =>
    cases run with
    | error acquire => exact (nativeGCIteratorByteAcquireRun_post dummy objectValue scratch hash registry graph initial.ready initial.heap initial.byteValid malloc addresses values initial.protectedCount
        object table count type state initial.present acquire).1
  | collectorHandoff iterator =>
    cases run with
    | collector acquire => exact (nativeGCIteratorByteAcquireRun_post dummy objectValue scratch hash registry graph initial.ready initial.heap initial.byteValid malloc addresses values initial.protectedCount
        object table count type state initial.present acquire).1
  | tracked iterator => exact (nativeGCIteratorInitial_tracked_post initial run).1

end LNF.Reducible
