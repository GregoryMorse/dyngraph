module

public import LNF.Reducible.SourceNativeGCIteratorClientReady

public section

/-! SAME normal completed row retains whole client readiness after the
selected scalar caller/destructor/GC_Del and whole lifetime release. Current
count/client geometry is derived from the initial cover and actual row. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def nativeGCDeletedRegistry (registry : NativeSetRegistry V) (allocations : List NativeWordBuffer) (heap : NativeByteHeap) : NativeSetRegistry V :=
  ⟨allocations, nativeAlignedByteWordHeap heap, registry.records⟩

theorem nativeGCDeleteUntrackedRun_keeps_owner (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (gcBase countAddress count : Nat)
    {afterAllocations : List NativeWordBuffer} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeGCDeleteUntrackedRun allocations heap gcBase 6 countAddress count afterAllocations after events)
    (valid : NativeWordAllocationsValid allocations) (owner : NativeWordBuffer) (live : owner ∈ allocations)
    (positive : 0 < owner.words) (separate : NativeWordBuffersDisjoint (nativeGCAllocationBuffer gcBase 6) owner) : owner ∈ afterAllocations := by
  rw [(nativeGCDeleteUntrackedRun_invalid allocations heap gcBase 6 countAddress count run valid (by decide)).1]
  apply nativeWordRetireAllocations_owner allocations _ owner live
  intro same
  have member := nativeWordAddress_member owner 0 positive
  have retiredMember : NativeWordMember (nativeGCAllocationBuffer gcBase 6) (nativeWordAddress owner 0) := by rw [← same]; exact member
  exact nativeWordBuffersDisjoint_member _ _ separate _ retiredMember member

theorem nativeGCDeleteUntrackedRun_registry_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (heap : NativeByteHeap) (matching : registry.heap = nativeAlignedByteWordHeap heap) (valid : NativeByteHeapValid heap)
    (gcBase : Nat) (addresses : NativeGCControlAddresses) (count : Nat)
    {afterAllocations : List NativeWordBuffer} {after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeGCDeleteUntrackedRun registry.allocations heap gcBase 6 addresses.count count afterAllocations after events)
    (protectedGC : NativeGCIteratorProtected scratch registry gcBase) (protectedCount : NativeGCCountClientProtected scratch registry addresses)
    (scratchSeparate : NativeWordBuffersDisjoint (nativeGCAllocationBuffer gcBase 6) (nativeSetTableBuffer scratch 8)) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeGCDeletedRegistry registry afterAllocations after) graph := by
  obtain ⟨afterCount, memory, release, counter, length⟩ := nativeGCDeleteUntrackedRun_project registry.allocations heap gcBase 6 addresses.count count run
  have middleValid := nativeOwnedByteRun_valid registry.allocations memory valid
  have afterValid : NativeByteHeapValid after := by cases release; exact nativeByteInvalidateHeap_valid _ middleValid _
  have allocationsEq := (nativeGCDeleteUntrackedRun_invalid registry.allocations heap gcBase 6 addresses.count count run ready.allocations (by decide)).1
  have allocationsValid : NativeWordAllocationsValid afterAllocations := by rw [allocationsEq]; exact nativeWordRetireAllocations_valid _ ready.allocations _
  have heapValid := nativeAlignedByteWordHeap_valid after afterValid
  have scratchOwned : NativeWordOwns afterAllocations (nativeSetTableBuffer scratch 8) := by
    rw [allocationsEq]
    exact nativeWordRetireAllocations_owns _ _ _ ready.scratchOwned (by change 0 < 16; decide) scratchSeparate
  have gcLive : nativeGCAllocationBuffer gcBase 6 ∈ registry.allocations := by
    cases run with
    | delete read counter release => cases release with | release live => exact live
  have aligned : gcBase % 8 = 0 := (ready.allocations.1 _ gcLive).2.1
  refine ⟨allocationsValid, heapValid, scratchOwned, ⟨?_, ready.receivers.separated⟩, ready.graphValid, ready.graphReady, ready.binding⟩
  intro object table state present
  have current := ready.receivers.fields object table state present
  have regions := protectedGC object table state present
  have countRegions := protectedCount.2 object table state present
  have objectFrame : ∀ address, NativeWordMember (nativeSetObjectBuffer object) address → nativeAlignedByteWordHeap after address = registry.heap address := by
    intro address member
    rw [matching]
    exact nativeGCDeleteUntrackedRun_view_frame registry.allocations heap gcBase 6 addresses.count count run _ regions.1.symm countRegions.1 aligned address member
  have tableFrame : ∀ address, NativeWordMember (nativeSetTableBuffer table state.array.entries.length) address → nativeAlignedByteWordHeap after address = registry.heap address := by
    intro address member
    rw [matching]
    exact nativeGCDeleteUntrackedRun_view_frame registry.allocations heap gcBase 6 addresses.count count run _ regions.2.1.symm countRegions.2 aligned address member
  have tablePositive : 0 < (nativeSetTableBuffer table state.array.entries.length).words := by
    have length : state.array.entries.length = 2 ^ state.array.tableBits := current.allocation.1
    have size : 0 < state.array.entries.length := by rw [length]; exact Nat.two_pow_pos _
    change 0 < 2 * state.array.entries.length
    omega
  have objectOwned : NativeWordOwns afterAllocations (nativeSetObjectBuffer object) := by
    rw [allocationsEq]
    exact nativeWordRetireAllocations_owns _ _ _ current.storage.1 (by change 0 < 25; decide) regions.1.symm
  have tableOwned : NativeWordOwns afterAllocations (nativeSetTableBuffer table state.array.entries.length) := by
    rw [allocationsEq]
    exact nativeWordRetireAllocations_owns _ _ _ current.storage.2.1 tablePositive regions.2.1.symm
  exact ⟨allocationsValid, heapValid, nativeSetStoredWords_client_frame registry.heap _ dummy objectValue object table state current.represented objectFrame tableFrame,
    ⟨objectOwned, tableOwned, current.storage.2.2⟩, current.countMatch, current.allocation, current.metadata,
    ⟨(fun external => ⟨nativeGCDeleteUntrackedRun_keeps_owner registry.allocations heap gcBase addresses.count count run ready.allocations _
      (current.ranges.1 external).1 tablePositive regions.2.1.symm, (current.ranges.1 external).2⟩), scratchOwned, current.ranges.2.2.1, current.ranges.2.2.2⟩⟩

variable {dummy : Nat} {objectValue : Nat → V} {scratch : Nat} {hash : V → Int}
variable {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {object table count type destructor tstate interpGCOffset base : Nat}
variable {state : SourceSetStoredState V} {source : V} {identity iterator slots : Nat} {fields : NativeSetIteratorFields}
variable {malloc : V → NativeSetReceiverState V → Nat → Option Nat} {gcMalloc : NativeSetRegistry V → Nat → Option Nat}
variable {addresses : NativeGCControlAddresses} {values : NativeGCControlValues} {events : List (SourceGraphSetEvent V)}
variable {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {creationEvents : List NativeByteMemoryEvent}

theorem nativeGraphGCIteratorRowRun_gc_delete_normal_ready
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (view : NativeGCCountWordView scratch registry initial.heap addresses base)
    (headSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.head) ⟨base, 1⟩)
    (lastSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) ⟨base, 1⟩)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some false) slots reads costs creationEvents)
    {callerHeap finalHeap : NativeWordHeap} {callerEvents destructorEvents : List NativeOwnedMemoryEvent}
    (caller : NativeGCIteratorCallerHandoffRun after.allocations after.heap iterator object count type destructor false callerHeap callerEvents)
    (body : NativeGCIteratorDestructorPrefixRun after.allocations callerHeap iterator object count false finalHeap destructorEvents)
    (phaseHeap : NativeByteHeap) (valid : NativeByteHeapValid phaseHeap) (matching : finalHeap = nativeAlignedByteWordHeap phaseHeap)
    {gcBase : Nat} {finalAllocations : List NativeWordBuffer} {finalByteHeap : NativeByteHeap} {deleteEvents : List NativeByteMemoryEvent}
    (sameIterator : iterator = nativeGCObjectAddress gcBase)
    (delete : NativeGCDeleteUntrackedRun after.allocations phaseHeap gcBase 6 addresses.count (values.count + 1) finalAllocations finalByteHeap deleteEvents) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeGCDeletedRegistry after finalAllocations finalByteHeap) result := by
  have ready := nativeGraphGCIteratorRowRun_destructor_normal_ready initial dummyPositive reference row caller body
  have post := nativeGraphGCIteratorRowRun_post initial dummyPositive reference row
  obtain ⟨otherBase, otherIterator, live, owned, protectedGC, header, held, tracked, positive⟩ := post.2.2.2 iterator rfl
  have sameBase : otherBase = gcBase := by unfold nativeGCObjectAddress at sameIterator otherIterator; omega
  subst otherBase
  obtain ⟨createdHeap, word, createdValid, oldCount, oldWord, coverRead, protectedCover, createdBase, createdIterator, createdSeparate⟩ :=
    nativeGraphGCIteratorRowRun_count_cover initial view headSeparate lastSeparate row
  have present := (nativeGraphGCIteratorRowRun_completed_post initial dummyPositive reference row).1.present
  have byteSeparate : ∀ kept : NativeWordBuffer, NativeWordBuffersDisjoint kept ⟨base, 1⟩ →
      NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨kept.base, 8 * kept.words⟩ := by
    intro kept separate
    have lower := view.lower
    have upper := view.upper
    change kept.base + 8 * kept.words ≤ base ∨ base + 8 ≤ kept.base at separate
    change addresses.count + 4 ≤ kept.base ∨ kept.base + 8 * kept.words ≤ addresses.count
    omega
  have countProtected : NativeGCCountClientProtected scratch (nativeSetIteratorAfterRegistry after finalHeap) addresses := by
    refine ⟨byteSeparate _ (protectedCover object table state present).2.2, ?_⟩
    intro peer peerTable peerState found
    exact ⟨byteSeparate _ (protectedCover peer peerTable peerState found).1, byteSeparate _ (protectedCover peer peerTable peerState found).2.1⟩
  have scratchSeparate := (protectedGC object table state present).2.2.symm
  exact nativeGCDeleteUntrackedRun_registry_ready dummy objectValue scratch hash _ result ready phaseHeap matching valid gcBase addresses (values.count + 1)
    delete protectedGC countProtected scratchSeparate

theorem nativeGraphGCIteratorRowRun_normal_teardown_readiness_exists
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (descriptor : NativeGCIteratorDeallocatorFields scratch registry type destructor initial.head initial.last)
    (view : NativeGCCountWordView scratch registry initial.heap addresses base)
    (headSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.head) ⟨base, 1⟩)
    (lastSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) ⟨base, 1⟩)
    (neighborRanges : initial.last = initial.head ∨ NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) (nativeGCPrefixBuffer initial.head))
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some false) slots reads costs creationEvents)
    (phaseHeap : NativeByteHeap) (valid : NativeByteHeapValid phaseHeap) (matching : after.heap = nativeAlignedByteWordHeap phaseHeap) :
    ∃ gcBase afterCount finalAllocations finalByteHeap scalarEvents,
      iterator = nativeGCObjectAddress gcBase ∧ NativeOwnedByteRun after.allocations scalarEvents phaseHeap afterCount ∧
      NativeByteReleaseStep after.allocations afterCount (nativeGCAllocationBuffer gcBase 6) finalAllocations finalByteHeap ∧
      scalarEvents.length = 20 ∧ NativeGraphClientReady dummy objectValue scratch hash (nativeGCDeletedRegistry after finalAllocations finalByteHeap) result ∧
      nativeByteLoadLE finalByteHeap addresses.count 4 = some values.count ∧ nativeAlignedByteWordHeap finalByteHeap object = some count ∧
      ¬ NativeWordOwns finalAllocations (nativeSetIteratorBuffer iterator) := by
  obtain ⟨callerHeap, callerEvents, caller⟩ := nativeGraphGCIteratorRowRun_caller_handoff_exists initial descriptor dummyPositive reference row
  obtain ⟨finalHeap, destructorEvents, body⟩ := nativeGraphGCIteratorRowRun_destructor_prefix_exists initial descriptor neighborRanges dummyPositive reference row caller
  obtain ⟨bodyHeap, bodyMatching, actualBody, length⟩ := nativeGraphGCIteratorRowRun_caller_destructor_scalar_prefix initial descriptor dummyPositive reference row caller body phaseHeap matching
  have bodyValid := nativeOwnedByteRun_valid after.allocations actualBody valid
  obtain ⟨gcBase, finalAllocations, finalByteHeap, deleteEvents, sameIterator, delete⟩ := nativeGraphGCIteratorRowRun_gc_delete_exists
    initial descriptor view headSeparate lastSeparate dummyPositive reference row caller body bodyHeap bodyValid bodyMatching.symm
  have finalReady := nativeGraphGCIteratorRowRun_gc_delete_normal_ready initial view headSeparate lastSeparate dummyPositive reference row caller body bodyHeap bodyValid bodyMatching.symm sameIterator delete
  have resultPost := nativeGraphGCIteratorRowRun_gc_delete_post initial descriptor view headSeparate lastSeparate dummyPositive reference row caller body bodyHeap bodyValid bodyMatching.symm sameIterator delete
  obtain ⟨afterCount, actualDelete, release, counter, deleteLength⟩ := nativeGCDeleteUntrackedRun_project after.allocations bodyHeap gcBase 6 addresses.count (values.count + 1) delete
  exact ⟨gcBase, afterCount, finalAllocations, finalByteHeap, nativeScalarWordTraceBytes (callerEvents ++ destructorEvents) ++ deleteEvents,
    sameIterator, nativeOwnedByteRun_append after.allocations actualBody actualDelete, release,
    by simp only [List.length_append]; omega, finalReady, resultPost.1, resultPost.2.1, resultPost.2.2.2.1⟩

end LNF.Reducible
