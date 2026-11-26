module

import LNF.NativeGCTrackContext
public import LNF.Reducible.SourceNativeGCByteAcquireFrame

public section

/-! Literal tracking stores retain mapped source client readiness from
ordinary node/head/current-tail range separation. Current tail is selected by
the actual head previous-word read. No GC list invariant or frame is assumed
as a final result. Header/payload and source records are unchanged. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def NativeGCTrackNeighborsProtected (scratch : Nat) (registry : NativeSetRegistry V) (head : Nat) : Prop :=
  ∀ object table state, registry.records object = some (table, state) →
    NativeSetClientProtected object table state.array.entries.length scratch (nativeGCPrefixBuffer head) ∧
      ∀ last, registry.heap (head + 8) = some last →
        NativeSetClientProtected object table state.array.entries.length scratch (nativeGCPrefixBuffer last)

theorem nativeGCTrackRun_registry_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (gcBase head : Nat) {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeGCTrackRun registry.allocations registry.heap gcBase head after events)
    (protectedGC : NativeGCIteratorProtected scratch registry gcBase) (neighbors : NativeGCTrackNeighborsProtected scratch registry head) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAfterRegistry registry after) graph := by
  have memory := (nativeGCTrackRun_memory registry.allocations registry.heap gcBase head run).1
  have heapValid := nativeOwnedMemoryRun_heap_valid registry.allocations ready.allocations memory ready.heap
  refine ⟨ready.allocations, heapValid, ready.scratchOwned, ⟨?_, ready.receivers.separated⟩, ready.graphValid, ready.graphReady, ready.binding⟩
  intro object table state present
  have current := ready.receivers.fields object table state present
  have node := protectedGC object table state present
  have other := neighbors object table state present
  have objectSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeGCPrefixBuffer_allocation_subview gcBase 6) (nativeWordSubview_refl _) node.1.symm
  have tableSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeGCPrefixBuffer_allocation_subview gcBase 6) (nativeWordSubview_refl _) node.2.1.symm
  exact ⟨ready.allocations, heapValid,
    nativeSetStoredWords_client_frame registry.heap after dummy objectValue object table state current.represented
      (nativeGCTrackRun_frame registry.allocations registry.heap gcBase head run _ objectSeparate other.1.1.symm
        (fun last found => (other.2 last found).1.symm))
      (nativeGCTrackRun_frame registry.allocations registry.heap gcBase head run _ tableSeparate other.1.2.1.symm
        (fun last found => (other.2 last found).2.1.symm)),
    current.storage, current.countMatch, current.allocation, current.metadata, current.ranges⟩

end LNF.Reducible
