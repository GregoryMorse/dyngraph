module

public import LNF.Reducible.SourceNativeSetIteratorBirth
public import LNF.Reducible.SourceNativeSetIteratorNext

public section

/-! Iterator field writes preserve all set receiver fields, while SAME set
calls preserve the protected iterator payload and its fields. Fresh creation
derives separation; selected table geometry retains it after resize/release.
These are client field/payload effects, not refcount/GC/library frames. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def NativeSetIteratorProtected (scratch : Nat) (registry : NativeSetRegistry V) (iterator : Nat) : Prop :=
  ∀ object table state, registry.records object = some (table, state) →
    NativeSetClientProtected object table state.array.entries.length scratch (nativeSetIteratorBuffer iterator)

theorem nativeSetIteratorBornRegistry_protected (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator object used : Nat) (fresh : NativeSetIteratorFresh registry.allocations iterator) :
    NativeSetIteratorProtected scratch (nativeSetIteratorBornRegistry registry iterator object used) iterator := by
  intro peer table state present
  have current := ready.receivers.fields peer table state present
  exact ⟨(nativeSetIteratorFresh_view registry.allocations iterator fresh _ current.storage.1).symm,
    (nativeSetIteratorFresh_view registry.allocations iterator fresh _ current.storage.2.1).symm,
    (nativeSetIteratorFresh_view registry.allocations iterator fresh _ ready.scratchOwned).symm⟩

@[expose] def nativeSetIteratorAfterRegistry (registry : NativeSetRegistry V) (heap : NativeWordHeap) : NativeSetRegistry V :=
  { registry with heap := heap }

theorem nativeSetIteratorNextRun_registry_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator : Nat) (fields : NativeSetIteratorFields) (table : Nat) (state : SourceSetStoredState V)
    {key : Option V} {failed : Bool} {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorNextRun registry.allocations registry.heap iterator fields dummy objectValue table state key failed after result events inspected)
    (protectedIterator : NativeSetIteratorProtected scratch registry iterator) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAfterRegistry registry after) graph := by
  have memory := nativeSetIteratorNextRun_memory registry.allocations registry.heap iterator fields dummy objectValue table state run
  have valid := nativeOwnedMemoryRun_heap_valid registry.allocations ready.allocations memory ready.heap
  refine ⟨ready.allocations, valid, ready.scratchOwned, ⟨?_, ready.receivers.separated⟩, ready.graphValid, ready.graphReady, ready.binding⟩
  intro peer peerTable peerState present
  have current := ready.receivers.fields peer peerTable peerState present
  have regions := protectedIterator peer peerTable peerState present
  have words := nativeSetStoredWords_client_frame registry.heap after dummy objectValue peer peerTable peerState current.represented
    (nativeSetIteratorNextRun_frame registry.allocations registry.heap iterator fields dummy objectValue table state run _ regions.1.symm)
    (nativeSetIteratorNextRun_frame registry.allocations registry.heap iterator fields dummy objectValue table state run _ regions.2.1.symm)
  exact ⟨ready.allocations, valid, words, current.storage, current.countMatch, current.allocation, current.metadata, current.ranges⟩

theorem nativeSetRegistryCall_iterator_frame (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (object : Nat) (request : NativeSetReceiverRequest V)
    {outcome : Option PythonSetMutationBranch} {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost}
    (call : NativeSetRegistryCall dummy objectValue scratch hash object request registry outcome result cost)
    (iterator : Nat) (owned : NativeWordOwns registry.allocations (nativeSetIteratorBuffer iterator))
    (protectedIterator : NativeSetIteratorProtected scratch registry iterator) (fields : NativeSetIteratorFields)
    (represented : NativeSetIteratorWords registry.heap iterator fields) :
    NativeWordOwns result.allocations (nativeSetIteratorBuffer iterator) ∧ NativeSetIteratorWords result.heap iterator fields ∧
      ∀ address, NativeWordMember (nativeSetIteratorBuffer iterator) address → result.heap address = registry.heap address := by
  obtain ⟨table, state, present, nativeCall, geometry, frames⟩ := call
  have frame := frames _ owned (by change 0 < 6; decide) (protectedIterator object table state present)
  exact ⟨frame.1, nativeSetIteratorWords_frame registry.heap result.heap iterator fields represented frame.2, frame.2⟩

theorem nativeSetRegistryCall_iterator_protected (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (object : Nat) (request : NativeSetReceiverRequest V)
    {outcome : Option PythonSetMutationBranch} {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost}
    (call : NativeSetRegistryCall dummy objectValue scratch hash object request registry outcome result cost)
    (iterator : Nat) (owned : NativeWordOwns registry.allocations (nativeSetIteratorBuffer iterator))
    (protectedIterator : NativeSetIteratorProtected scratch registry iterator) :
    NativeSetIteratorProtected scratch (nativeSetRegistryWrite registry object result) iterator := by
  obtain ⟨table, state, present, nativeCall, geometry, frames⟩ := call
  have regions := protectedIterator object table state present
  intro peer peerTable peerState peerPresent
  by_cases selected : peer = object
  · subst peer
    rw [nativeSetRegistryWrite_self] at peerPresent
    have same := Option.some.inj peerPresent
    cases same
    exact ⟨regions.1, nativeSetCurrentTableGeometry_disjoint registry.allocations object table state.array.entries.length result geometry _ owned regions.1 regions.2.1, regions.2.2⟩
  · rw [nativeSetRegistryWrite_other registry object peer result selected] at peerPresent
    exact protectedIterator peer peerTable peerState peerPresent

end LNF.Reducible
