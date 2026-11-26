module

public import LNF.Reducible.SourceNativeGraphGCIteratorFree
import LNF.NativeGCUntrackByte

public section

/-! Normal SAME row/caller/selected destructor derives whole mapped-client
readiness from its ordinary initial representation. Counter and unlink frames
preserve every current object/table, not a separately supplied final state. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeReferenceCountRun_protected_registry_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (object : Nat) {adding : Bool} {count : Nat} {after : NativeWordHeap} {deallocate : Bool} {events : List NativeOwnedMemoryEvent}
    (run : NativeReferenceCountRun registry.allocations registry.heap object adding count after deallocate events)
    (protectedView : NativeSetRegistryViewProtected scratch registry (nativeReferenceCountBuffer object)) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAfterRegistry registry after) graph := by
  have memory := nativeReferenceCountRun_memory registry.allocations registry.heap object run
  have heapValid := nativeOwnedMemoryRun_heap_valid registry.allocations ready.allocations memory ready.heap
  refine ⟨ready.allocations, heapValid, ready.scratchOwned, ⟨?_, ready.receivers.separated⟩, ready.graphValid, ready.graphReady, ready.binding⟩
  intro peer table state present
  have current := ready.receivers.fields peer table state present
  have regions := protectedView peer table state present
  exact ⟨ready.allocations, heapValid, nativeSetStoredWords_client_frame registry.heap after dummy objectValue peer table state current.represented
    (nativeReferenceCountRun_frame registry.allocations registry.heap object run _ regions.1.symm)
    (nativeReferenceCountRun_frame registry.allocations registry.heap object run _ regions.2.1.symm),
    current.storage, current.countMatch, current.allocation, current.metadata, current.ranges⟩

theorem nativeReferenceDeallocatorHandoffRun_registry_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (object type destructor : Nat) {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeReferenceDeallocatorHandoffRun registry.allocations registry.heap object type destructor after events)
    (protectedView : NativeSetRegistryViewProtected scratch registry (nativeReferenceCountBuffer object)) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAfterRegistry registry after) graph := by
  cases run with
  | handoff reference loads => exact nativeReferenceCountRun_protected_registry_ready dummy objectValue scratch hash registry graph ready object reference protectedView

theorem nativeGCUntrackRun_registry_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (gcBase : Nat) {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeGCUntrackRun registry.allocations registry.heap gcBase after events)
    (protectedNode : NativeSetRegistryViewProtected scratch registry (nativeGCPrefixBuffer gcBase))
    (neighbors : ∀ next previous, NativeGCWords registry.heap gcBase next previous → next ≠ 0 →
      NativeSetRegistryViewProtected scratch registry (nativeGCPrefixBuffer (nativeGCPreviousAddress previous)) ∧
      NativeSetRegistryViewProtected scratch registry (nativeGCPrefixBuffer next)) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAfterRegistry registry after) graph := by
  have memory := (nativeGCUntrackRun_memory registry.allocations registry.heap gcBase run).1
  have heapValid := nativeOwnedMemoryRun_heap_valid registry.allocations ready.allocations memory ready.heap
  refine ⟨ready.allocations, heapValid, ready.scratchOwned, ⟨?_, ready.receivers.separated⟩, ready.graphValid, ready.graphReady, ready.binding⟩
  intro object table state present
  have current := ready.receivers.fields object table state present
  have node := protectedNode object table state present
  have objectFrame := nativeGCUntrackRun_frame registry.allocations registry.heap gcBase run _ node.1.symm (by
    intro next previous words nonzero
    have other := neighbors next previous words nonzero
    exact ⟨(other.1 object table state present).1.symm, (other.2 object table state present).1.symm⟩)
  have tableFrame := nativeGCUntrackRun_frame registry.allocations registry.heap gcBase run _ node.2.1.symm (by
    intro next previous words nonzero
    have other := neighbors next previous words nonzero
    exact ⟨(other.1 object table state present).2.1.symm, (other.2 object table state present).2.1.symm⟩)
  exact ⟨ready.allocations, heapValid, nativeSetStoredWords_client_frame registry.heap after dummy objectValue object table state current.represented objectFrame tableFrame,
    current.storage, current.countMatch, current.allocation, current.metadata, current.ranges⟩

theorem nativeGCIteratorDestructorPrefixRun_registry_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator object table count : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    {failed : Bool} {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeGCIteratorDestructorPrefixRun registry.allocations registry.heap iterator object count failed after events)
    (protectedNode : NativeSetRegistryViewProtected scratch registry (nativeGCPrefixBuffer (iterator - 16)))
    (neighbors : ∀ next previous, NativeGCWords registry.heap (iterator - 16) next previous → next ≠ 0 →
      NativeSetRegistryViewProtected scratch registry (nativeGCPrefixBuffer (nativeGCPreviousAddress previous)) ∧
      NativeSetRegistryViewProtected scratch registry (nativeGCPrefixBuffer next)) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAfterRegistry registry after) graph := by
  cases run with
  | normal untrack read => exact nativeGCUntrackRun_registry_ready dummy objectValue scratch hash registry graph ready (iterator - 16) untrack protectedNode neighbors
  | early untrack read objectPositive reference =>
    have middleReady := nativeGCUntrackRun_registry_ready dummy objectValue scratch hash registry graph ready (iterator - 16) untrack protectedNode neighbors
    exact nativeReferenceCountRun_registry_ready dummy objectValue scratch hash _ graph middleReady object table state present reference

variable {dummy : Nat} {objectValue : Nat → V} {scratch : Nat} {hash : V → Int}
variable {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {object table count type destructor tstate interpGCOffset : Nat}
variable {state : SourceSetStoredState V} {source : V} {identity iterator slots : Nat} {fields : NativeSetIteratorFields}
variable {malloc : V → NativeSetReceiverState V → Nat → Option Nat} {gcMalloc : NativeSetRegistry V → Nat → Option Nat}
variable {addresses : NativeGCControlAddresses} {values : NativeGCControlValues} {events : List (SourceGraphSetEvent V)}
variable {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {creationEvents : List NativeByteMemoryEvent}

theorem nativeGraphGCIteratorRowRun_caller_normal_ready
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some false) slots reads costs creationEvents)
    {callerHeap : NativeWordHeap} {callerEvents : List NativeOwnedMemoryEvent}
    (caller : NativeGCIteratorCallerHandoffRun after.allocations after.heap iterator object count type destructor false callerHeap callerEvents) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAfterRegistry after callerHeap) result := by
  have post := nativeGraphGCIteratorRowRun_post initial dummyPositive reference row
  obtain ⟨gcBase, sameIterator, live, owned, protectedGC, header, held, tracked, positive⟩ := post.2.2.2 iterator rfl
  have refSubview : NativeWordSubview (nativeReferenceCountBuffer iterator) (nativeGCAllocationBuffer gcBase 6) := by
    rw [sameIterator]; exact ⟨2, rfl, by change 2 + 1 ≤ 2 + 6; decide⟩
  have protectedRef : NativeSetRegistryViewProtected scratch after (nativeReferenceCountBuffer iterator) := by
    intro peer peerTable peerState present
    have old := protectedGC peer peerTable peerState present
    exact ⟨nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) refSubview old.1,
      nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) refSubview old.2.1,
      nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) refSubview old.2.2⟩
  cases caller with
  | normal exit handoff =>
    have ready := (nativeGraphGCIteratorRowRun_normal_exhaustion_post initial dummyPositive reference row exit).1
    exact nativeReferenceDeallocatorHandoffRun_registry_ready dummy objectValue scratch hash _ result ready iterator type destructor handoff protectedRef

theorem nativeGraphGCIteratorRowRun_destructor_normal_ready
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some false) slots reads costs creationEvents)
    {callerHeap finalHeap : NativeWordHeap} {callerEvents destructorEvents : List NativeOwnedMemoryEvent}
    (caller : NativeGCIteratorCallerHandoffRun after.allocations after.heap iterator object count type destructor false callerHeap callerEvents)
    (body : NativeGCIteratorDestructorPrefixRun after.allocations callerHeap iterator object count false finalHeap destructorEvents) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAfterRegistry after finalHeap) result := by
  have ready := nativeGraphGCIteratorRowRun_caller_normal_ready initial dummyPositive reference row caller
  obtain ⟨gcBase, sameIterator, live, words, headWord, headOwned, lastOwned, headWhole, lastWhole, headProtected, lastProtected, positive⟩ :=
    nativeGraphGCIteratorRowRun_caller_neighbors initial dummyPositive reference row caller
  have post := nativeGraphGCIteratorRowRun_post initial dummyPositive reference row
  obtain ⟨otherBase, otherIterator, gcLive, owned, protectedGC, header, held, tracked, headPositive⟩ := post.2.2.2 iterator rfl
  have sameBase : otherBase = gcBase := by unfold nativeGCObjectAddress at sameIterator otherIterator; omega
  subst otherBase
  have fromObject : iterator - 16 = gcBase := by rw [sameIterator]; exact nativeGCObjectAddress_prefix gcBase
  have protectedNode : NativeSetRegistryViewProtected scratch (nativeSetIteratorAfterRegistry after callerHeap) (nativeGCPrefixBuffer (iterator - 16)) := by
    intro peer peerTable peerState present
    have old := protectedGC peer peerTable peerState present
    rw [fromObject]
    have sub := nativeGCPrefixBuffer_allocation_subview gcBase 6
    exact ⟨nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) sub old.1,
      nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) sub old.2.1,
      nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) sub old.2.2⟩
  have lastValid := nativeWordOwns_valid registry.allocations initial.ready.allocations _ initial.lastOwned
  have lastBound : initial.last < 2 ^ 64 := by have wide := lastValid.2.2; change initial.last + 16 < 2 ^ 64 at wide; omega
  have lastAligned : initial.last % 4 = 0 := by have aligned := lastValid.2.1; change initial.last % 8 = 0 at aligned; omega
  have masked := nativeGCPreviousAddress_aligned initial.last lastBound lastAligned
  have neighbors : ∀ next previous, NativeGCWords callerHeap (iterator - 16) next previous → next ≠ 0 →
      NativeSetRegistryViewProtected scratch (nativeSetIteratorAfterRegistry after callerHeap) (nativeGCPrefixBuffer (nativeGCPreviousAddress previous)) ∧
      NativeSetRegistryViewProtected scratch (nativeSetIteratorAfterRegistry after callerHeap) (nativeGCPrefixBuffer next) := by
    intro next previous current nonzero
    rw [fromObject] at current
    have sameNext := Option.some.inj (current.1.symm.trans words.1)
    have samePrevious := Option.some.inj (current.2.symm.trans words.2)
    subst next
    subst previous
    rw [masked]
    exact ⟨lastProtected, headProtected⟩
  have present := (nativeGraphGCIteratorRowRun_completed_post initial dummyPositive reference row).1.present
  exact nativeGCIteratorDestructorPrefixRun_registry_ready dummy objectValue scratch hash _ result ready iterator object table count state present body protectedNode neighbors

end LNF.Reducible
