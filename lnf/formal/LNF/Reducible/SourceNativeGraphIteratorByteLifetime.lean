module

public import LNF.Reducible.SourceNativeSetByteLifetime
public import LNF.Reducible.SourceNativeGCIteratorFreeReady

public section

/-! SAME represented current field/call row has complete byte-library client
payload/lifetime realization. GC creation and normal scalar teardown compose
with it at internally derived projections. Callback/error/key/dictionary/
external-library/thread/ABI implementation effects remain separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGraphIteratorRowRun_byte_lifetime (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    ∀ heap, NativeWordAllocationsValid registry.allocations → NativeByteHeapValid heap → registry.heap = nativeAlignedByteWordHeap heap →
      ∃ afterHeap byteEvents, nativeAlignedByteWordHeap afterHeap = after.heap ∧ NativeByteLibraryLifetimeRun registry.allocations heap byteEvents after.allocations afterHeap := by
  induction run with
  | done entries fields registry graph afterHeap resultFields reads found scan =>
    intro heap valid heapValid matching
    obtain ⟨scanHeap, scanMatching, actual⟩ := nativeOwnedMemoryRun_library_lifetime registry.allocations valid
      (nativeSetIteratorNextRun_memory registry.allocations registry.heap iterator fields dummy objectValue table state scan) heap matching
    exact ⟨scanHeap, _, scanMatching, actual⟩
  | @error entries fields nextFields target registry after graph result afterHeap event reads cost found scan step =>
    intro heap valid heapValid matching
    obtain ⟨scanHeap, scanMatching, actualScan⟩ := nativeOwnedMemoryRun_library_lifetime registry.allocations valid
      (nativeSetIteratorNextRun_memory registry.allocations registry.heap iterator fields dummy objectValue table state scan) heap matching
    have scanValid := (nativeByteLibraryLifetimeRun_valid actualScan valid heapValid).2
    obtain ⟨callHeap, callEvents, callMatching, actualCall⟩ := nativeGraphCallStep_byte_lifetime dummy objectValue scratch hash step valid scanHeap scanValid scanMatching.symm
    exact ⟨callHeap, _, callMatching, nativeByteLibraryLifetimeRun_append actualScan actualCall⟩
  | @next entries fields nextFields resultFields target registry middle after graph nextGraph result afterHeap event events failed reads more inspected cost costs found scan step tail ih =>
    intro heap valid heapValid matching
    obtain ⟨scanHeap, scanMatching, actualScan⟩ := nativeOwnedMemoryRun_library_lifetime registry.allocations valid
      (nativeSetIteratorNextRun_memory registry.allocations registry.heap iterator fields dummy objectValue table state scan) heap matching
    have scanValid := (nativeByteLibraryLifetimeRun_valid actualScan valid heapValid).2
    obtain ⟨callHeap, callEvents, callMatching, actualCall⟩ := nativeGraphCallStep_byte_lifetime dummy objectValue scratch hash step valid scanHeap scanValid scanMatching.symm
    have callValid := nativeByteLibraryLifetimeRun_valid actualCall valid scanValid
    obtain ⟨tailHeap, tailEvents, tailMatching, actualTail⟩ := ih callHeap callValid.1 callValid.2 callMatching.symm
    exact ⟨tailHeap, _, tailMatching, nativeByteLibraryLifetimeRun_append (nativeByteLibraryLifetimeRun_append actualScan actualCall) actualTail⟩

variable {dummy : Nat} {objectValue : Nat → V} {scratch : Nat} {hash : V → Int}
variable {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {object table count type tstate interpGCOffset : Nat}
variable {state : SourceSetStoredState V} {source : V} {identity iterator slots : Nat} {fields : NativeSetIteratorFields} {failed : Bool}
variable {malloc : V → NativeSetReceiverState V → Nat → Option Nat} {gcMalloc : NativeSetRegistry V → Nat → Option Nat}
variable {addresses : NativeGCControlAddresses} {values : NativeGCControlValues} {events : List (SourceGraphSetEvent V)}
variable {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {creationEvents : List NativeByteMemoryEvent}

theorem nativeGraphGCIteratorRowRun_byte_lifetime
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (run : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents) :
    ∃ afterHeap byteEvents, nativeAlignedByteWordHeap afterHeap = after.heap ∧ NativeByteLibraryLifetimeRun registry.allocations initial.heap byteEvents after.allocations afterHeap := by
  cases run with
  | completed creation row =>
    rename_i created createdHeap
    obtain ⟨owner, allocatedHeap, allocation, actualCreation⟩ := nativeGCIteratorByteTrackRun_memory dummy objectValue scratch hash registry graph initial.ready initial.heap initial.byteValid
      gcMalloc addresses values initial.protectedCount object table count type tstate interpGCOffset state initial.present creation
    have allocationValid := nativeByteAllocateStep_valid allocation initial.ready.allocations initial.byteValid
    have createdValid := nativeOwnedByteRun_valid created.allocations actualCreation allocationValid.2
    have createdReady := nativeGCIteratorInitial_ready initial creation
    have createdMatching := (nativeGCIteratorInitial_prefix initial creation).1
    obtain ⟨afterHeap, rowEvents, afterMatching, actualRow⟩ := nativeGraphIteratorRowRun_byte_lifetime dummy objectValue scratch hash source identity malloc iterator object table state row
      createdHeap createdReady.allocations createdValid createdMatching
    have gcPrefix : NativeByteLibraryLifetimeRun registry.allocations initial.heap
        (.allocate owner :: creationEvents.map (fun event => NativeByteLibraryLifetimeEvent.memory (.scalar event))) created.allocations createdHeap :=
      .next (.allocate allocation) (nativeOwnedByteRun_library_lifetime created.allocations actualCreation)
    exact ⟨afterHeap, _, afterMatching, nativeByteLibraryLifetimeRun_append gcPrefix actualRow⟩

variable {destructor base : Nat}

theorem nativeGraphGCIteratorRowRun_byte_normal_teardown_exists
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (descriptor : NativeGCIteratorDeallocatorFields scratch registry type destructor initial.head initial.last)
    (view : NativeGCCountWordView scratch registry initial.heap addresses base)
    (headSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.head) ⟨base, 1⟩)
    (lastSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) ⟨base, 1⟩)
    (neighborRanges : initial.last = initial.head ∨ NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) (nativeGCPrefixBuffer initial.head))
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some false) slots reads costs creationEvents) :
    ∃ finalAllocations finalHeap byteEvents,
      NativeByteLibraryLifetimeRun registry.allocations initial.heap byteEvents finalAllocations finalHeap ∧
      NativeGraphClientReady dummy objectValue scratch hash (nativeGCDeletedRegistry after finalAllocations finalHeap) result ∧
      nativeByteLoadLE finalHeap addresses.count 4 = some values.count ∧ nativeAlignedByteWordHeap finalHeap object = some count ∧
      ¬ NativeWordOwns finalAllocations (nativeSetIteratorBuffer iterator) := by
  obtain ⟨rowHeap, rowEvents, rowMatching, actualRow⟩ := nativeGraphGCIteratorRowRun_byte_lifetime initial row
  have rowValid := nativeByteLibraryLifetimeRun_valid actualRow initial.ready.allocations initial.byteValid
  obtain ⟨gcBase, afterCount, finalAllocations, finalHeap, scalarEvents, sameIterator, actualScalar, release, length, ready, generationCount, setCount, invalid⟩ :=
    nativeGraphGCIteratorRowRun_normal_teardown_readiness_exists initial descriptor view headSeparate lastSeparate neighborRanges dummyPositive reference row rowHeap rowValid.2 rowMatching.symm
  have scalar := nativeOwnedByteRun_library_lifetime after.allocations actualScalar
  have finalRelease : NativeByteLibraryLifetimeRun after.allocations afterCount [.release (nativeGCAllocationBuffer gcBase 6)] finalAllocations finalHeap :=
    .next (.release release) (.done _ _)
  exact ⟨finalAllocations, finalHeap, _, nativeByteLibraryLifetimeRun_append (nativeByteLibraryLifetimeRun_append actualRow scalar) finalRelease,
    ready, generationCount, setCount, invalid⟩

theorem nativeGCIteratorByteTrackRun_byte_lifetime
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    {outcome : NativeGCIteratorTrackOutcome} {created : NativeSetRegistry V} {createdHeap : NativeByteHeap}
    (run : NativeGCIteratorByteTrackRun gcMalloc addresses values object state.metadata.used count type tstate interpGCOffset
      registry initial.heap outcome created createdHeap creationEvents) :
    ∃ byteEvents, NativeByteLibraryLifetimeRun registry.allocations initial.heap byteEvents created.allocations createdHeap := by
  cases run with
  | error acquire =>
    cases acquire with
    | error prologue =>
      cases prologue with
      | error registry allocation =>
        cases allocation with
        | error matching response => exact ⟨[.allocationFailure 64], .next (.allocationFailure registry.allocations initial.heap 64) (.done _ _)⟩
  | collector acquire =>
    cases acquire with
    | collector prologue =>
      obtain ⟨owner, allocatedHeap, allocation, actual⟩ := nativeGCIteratorBytePrologueRun_memory gcMalloc addresses values prologue
      exact ⟨_, .next (.allocate allocation) (nativeOwnedByteRun_library_lifetime _ actual)⟩
  | track acquire context binding track actual =>
    have creation := NativeGCIteratorByteTrackRun.track acquire context binding track actual
    obtain ⟨owner, allocatedHeap, allocation, memory⟩ := nativeGCIteratorByteTrackRun_memory dummy objectValue scratch hash registry graph initial.ready initial.heap initial.byteValid
      gcMalloc addresses values initial.protectedCount object table count type tstate interpGCOffset state initial.present creation
    exact ⟨_, .next (.allocate allocation) (nativeOwnedByteRun_library_lifetime _ memory)⟩

theorem nativeGraphGCIteratorRowRun_byte_prefix
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    {outcome : NativeGCIteratorTrackOutcome} {optionalFields : Option NativeSetIteratorFields} {failure : Option Bool}
    (run : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph outcome events after result optionalFields failure slots reads costs creationEvents) :
    ∃ afterHeap byteEvents, nativeAlignedByteWordHeap afterHeap = after.heap ∧ NativeByteLibraryLifetimeRun registry.allocations initial.heap byteEvents after.allocations afterHeap := by
  cases run with
  | error creation | collector creation =>
    obtain ⟨byteEvents, actual⟩ := nativeGCIteratorByteTrackRun_byte_lifetime initial creation
    exact ⟨_, byteEvents, (nativeGCIteratorInitial_prefix initial creation).1.symm, actual⟩
  | completed creation row => exact nativeGraphGCIteratorRowRun_byte_lifetime initial (.completed creation row)

theorem nativeGraphGCIteratorByteRow_exists
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (reference : graph.refs true source = some object)
    (valid : ∀ target, target ∈ pythonSetKeys (state.array.entries.map sourceSetProbeSlot) → NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity, malloc target⟩)
    (registered : ∀ target, target ∈ pythonSetKeys (state.array.entries.map sourceSetProbeSlot) → ∃ receiver, graph.refs false target = some receiver) :
    ∃ outcome sourceEvents finalRegistry finalGraph optionalFields failure inspected wordReads callCosts birthEvents finalHeap byteEvents,
      NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
        registry initial.heap graph outcome sourceEvents finalRegistry finalGraph optionalFields failure inspected wordReads callCosts birthEvents ∧
      NativeByteLibraryLifetimeRun registry.allocations initial.heap byteEvents finalRegistry.allocations finalHeap ∧
      nativeAlignedByteWordHeap finalHeap = finalRegistry.heap ∧ NativeByteHeapValid finalHeap ∧
      (failure = some false → NativeGraphClientReady dummy objectValue scratch hash finalRegistry finalGraph) := by
  obtain ⟨outcome, sourceEvents, finalRegistry, finalGraph, optionalFields, failure, inspected, wordReads, callCosts, birthEvents, sourceRun⟩ :=
    nativeGraphGCIteratorRowRun_exists initial dummyPositive dummyBound reference valid registered
  obtain ⟨finalHeap, byteEvents, finalMatching, actual⟩ := nativeGraphGCIteratorRowRun_byte_prefix initial sourceRun
  have heapValid := (nativeByteLibraryLifetimeRun_valid actual initial.ready.allocations initial.byteValid).2
  have ready := (nativeGraphGCIteratorRowRun_post initial dummyPositive reference sourceRun).2.2.1
  exact ⟨outcome, sourceEvents, finalRegistry, finalGraph, optionalFields, failure, inspected, wordReads, callCosts, birthEvents, finalHeap, byteEvents,
    sourceRun, actual, finalMatching, heapValid, ready⟩

end LNF.Reducible
