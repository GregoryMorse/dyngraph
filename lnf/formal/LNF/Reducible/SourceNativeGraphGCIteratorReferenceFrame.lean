module

public import LNF.Reducible.SourceNativeGCIteratorOwner
import LNF.Reducible.SourceNativeGraphNextFrame
import LNF.Reducible.SourceNativeGraphNextNested

public section

/-! The outgoing count frame follows SAME field/pred-add rows with a WHOLE
GC owner and borrowed six-word iterator. It does not require the borrowed view
to be a separate allocation. Failed calls retain their actual writes/owner.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGraphIteratorGCRowRun_outgoing_words (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (gcBase object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc (nativeGCObjectAddress gcBase) object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    NativeGraphClientReady dummy objectValue scratch hash registry graph → graph.refs true source = some object → registry.records object = some (table, state) →
      nativeGCAllocationBuffer gcBase 6 ∈ registry.allocations → NativeGCIteratorProtected scratch registry gcBase →
      ∀ address, NativeWordMember (nativeSetObjectBuffer object) address → after.heap address = registry.heap address := by
  induction run with
  | done entries fields registry graph afterHeap resultFields reads found scan =>
    intro ready reference present live protectedGC address member
    have protectedIterator := nativeGCIteratorProtected_client scratch registry gcBase protectedGC
    exact nativeSetIteratorNextRun_frame registry.allocations registry.heap (nativeGCObjectAddress gcBase) fields dummy objectValue table state scan _
      (protectedIterator object table state present).1.symm address member
  | @error entries fields nextFields target registry after graph result afterHeap event reads cost found scan step =>
    intro ready reference present live protectedGC address member
    have protectedIterator := nativeGCIteratorProtected_client scratch registry gcBase protectedGC
    have nextReady := nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready (nativeGCObjectAddress gcBase) fields table state scan protectedIterator
    have preserved := nativeGraphPredCallStep_outgoing_client_frame dummy objectValue scratch hash source target identity (malloc target) step nextReady object table state reference present
    exact (preserved.2.2.1 address member).trans
      (nativeSetIteratorNextRun_frame registry.allocations registry.heap (nativeGCObjectAddress gcBase) fields dummy objectValue table state scan _
        (protectedIterator object table state present).1.symm address member)
  | @next entries fields nextFields resultFields target registry middle after graph nextGraph result afterHeap event events failed reads more inspected cost costs found scan step tail ih =>
    intro ready reference present live protectedGC address member
    have protectedIterator := nativeGCIteratorProtected_client scratch registry gcBase protectedGC
    have nextReady := nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready (nativeGCObjectAddress gcBase) fields table state scan protectedIterator
    have middleReady := nativeGraphCallStep_client_ready dummy objectValue scratch hash step rfl nextReady
    have preserved := nativeGraphPredCallStep_outgoing_client_frame dummy objectValue scratch hash source target identity (malloc target) step nextReady object table state reference present
    have owners := nativeGraphCallStep_gc_iterator_owner dummy objectValue scratch hash step gcBase live protectedGC
    have refs := nativeGraphCallStep_refs dummy objectValue scratch hash step
    have middleReference : nextGraph.refs true source = some object := by rw [refs]; exact reference
    exact (ih middleReady middleReference preserved.1 owners.1 owners.2.1 address member).trans
      ((preserved.2.2.1 address member).trans
        (nativeSetIteratorNextRun_frame registry.allocations registry.heap (nativeGCObjectAddress gcBase) fields dummy objectValue table state scan _
          (protectedIterator object table state present).1.symm address member))

theorem nativeGraphIteratorGCRowRun_prefix_frame (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (gcBase object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc (nativeGCObjectAddress gcBase) object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    nativeGCAllocationBuffer gcBase 6 ∈ registry.allocations → NativeGCIteratorProtected scratch registry gcBase →
      ∀ address, NativeWordMember (nativeGCPrefixBuffer gcBase) address → after.heap address = registry.heap address := by
  have separate := (nativeGCPrefix_object_disjoint gcBase 6).symm
  induction run with
  | done entries fields registry graph afterHeap resultFields reads found scan =>
    intro live protectedGC address member
    exact nativeSetIteratorNextRun_frame registry.allocations registry.heap (nativeGCObjectAddress gcBase) fields dummy objectValue table state scan _ separate address member
  | @error entries fields nextFields target registry after graph result afterHeap event reads cost found scan step =>
    intro live protectedGC address member
    have frame := nativeSetIteratorNextRun_frame registry.allocations registry.heap (nativeGCObjectAddress gcBase) fields dummy objectValue table state scan _ separate address member
    have retained := nativeGraphCallStep_gc_iterator_owner dummy objectValue scratch hash step gcBase live protectedGC
    exact (retained.2.2 address (nativeWordSubview_member _ _ (nativeGCPrefixBuffer_allocation_subview gcBase 6) address member)).trans frame
  | @next entries fields nextFields resultFields target registry middle after graph nextGraph result afterHeap event events failed reads more inspected cost costs found scan step tail ih =>
    intro live protectedGC address member
    have frame := nativeSetIteratorNextRun_frame registry.allocations registry.heap (nativeGCObjectAddress gcBase) fields dummy objectValue table state scan _ separate address member
    have retained := nativeGraphCallStep_gc_iterator_owner dummy objectValue scratch hash step gcBase live protectedGC
    exact (ih retained.1 retained.2.1 address member).trans
      ((retained.2.2 address (nativeWordSubview_member _ _ (nativeGCPrefixBuffer_allocation_subview gcBase 6) address member)).trans frame)

theorem nativeGraphIteratorGCRowRun_outgoing_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (gcBase object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc (nativeGCObjectAddress gcBase) object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    NativeGraphClientReady dummy objectValue scratch hash registry graph → graph.refs true source = some object → registry.records object = some (table, state) →
      nativeGCAllocationBuffer gcBase 6 ∈ registry.allocations → NativeGCIteratorProtected scratch registry gcBase →
      NativeSetReceiverReady dummy objectValue object scratch (nativeSetRegistryReceiver after table state) := by
  induction run with
  | done entries fields registry graph afterHeap resultFields reads found scan =>
    intro ready reference present live protectedGC
    have protectedIterator := nativeGCIteratorProtected_client scratch registry gcBase protectedGC
    exact (nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready (nativeGCObjectAddress gcBase) fields table state scan protectedIterator).receivers.fields object table state present
  | @error entries fields nextFields target registry after graph result afterHeap event reads cost found scan step =>
    intro ready reference present live protectedGC
    have protectedIterator := nativeGCIteratorProtected_client scratch registry gcBase protectedGC
    have nextReady := nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready (nativeGCObjectAddress gcBase) fields table state scan protectedIterator
    exact (nativeGraphPredCallStep_outgoing_client_frame dummy objectValue scratch hash source target identity (malloc target) step nextReady object table state reference present).2.1
  | @next entries fields nextFields resultFields target registry middle after graph nextGraph result afterHeap event events failed reads more inspected cost costs found scan step tail ih =>
    intro ready reference present live protectedGC
    have protectedIterator := nativeGCIteratorProtected_client scratch registry gcBase protectedGC
    have nextReady := nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready (nativeGCObjectAddress gcBase) fields table state scan protectedIterator
    have middleReady := nativeGraphCallStep_client_ready dummy objectValue scratch hash step rfl nextReady
    have preserved := nativeGraphPredCallStep_outgoing_client_frame dummy objectValue scratch hash source target identity (malloc target) step nextReady object table state reference present
    have owners := nativeGraphCallStep_gc_iterator_owner dummy objectValue scratch hash step gcBase live protectedGC
    have refs := nativeGraphCallStep_refs dummy objectValue scratch hash step
    have middleReference : nextGraph.refs true source = some object := by rw [refs]; exact reference
    exact ih middleReady middleReference preserved.1 owners.1 owners.2.1

end LNF.Reducible
