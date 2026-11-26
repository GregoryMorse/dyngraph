module

public import LNF.Reducible.SourceNativeSetAddReference

public section

/-! SAME reference-augmented add result updates graph API/source records.
Ordinary initial current graph references/record binding construct the packet,
including actual partial resize failure. Native comparison-error/callback,
hashing/dictionary implementation and global reference histories stay open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeSetRegistryAddReferenceRun_graph_step (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (binding : NativeGraphSetBinding registry graph)
    (role : Bool) (node : V) (object : Nat) (reference : graph.refs role node = some object)
    (record : SourceSetObjectRecord V) (found : graph.store object = some record) (before : SourceSetStoredState V) (completed : record.outcome = .finished before)
    (query : V) (identity count : Nat) (malloc : NativeSetReceiverState V → Nat → Option Nat) (keyMatches : objectValue identity = query)
    {disposition : NativeSetAddReferenceDisposition} {after : NativeSetRegistry V} {cost : SourceSetCallCost} {acquireEvents suffix : List NativeOwnedMemoryEvent}
    (run : NativeSetRegistryAddReferenceRun dummy objectValue scratch hash registry object query identity count malloc disposition after cost acquireEvents suffix) :
    ∃ next event,
      SourceGraphSetStep 16 hash nativeSetHashWord64 objectValue event graph next (sourceSetMethodFailed true (nativeSetAddReferenceOutcome disposition)) ∧
      NativeGraphSetBinding after next ∧ next.refs = graph.refs := by
  obtain ⟨heldHeap, result, acquire, call, records, allocations⟩ := nativeSetRegistryAddReferenceRun_client dummy objectValue scratch hash registry object query identity count malloc run
  obtain ⟨table, observed⟩ := binding object record found
  have present : registry.records object = some (table, before) := by simpa only [completed, sourceSetStoredReturned] using observed
  obtain ⟨currentTable, currentState, currentPresent, receiver, geometry, frames⟩ := call
  have same : (table, before) = (currentTable, currentState) := Option.some.inj (present.symm.trans currentPresent)
  cases same
  let request : NativeSetReceiverRequest V := ⟨true, query, identity, malloc⟩
  let held := nativeSetIteratorAfterRegistry registry heldHeap
  let sourceRequest := nativeGraphSourceRequest request (nativeSetRegistryReceiver held table before)
  let next := sourceGraphSetWrite graph object (sourceSetObjectCallRecord record sourceRequest before result.state (nativeSetAddReferenceOutcome disposition) cost)
  let event : SourceGraphSetEvent V := .call role node sourceRequest
  have source := nativeSetReceiverCall_source dummy objectValue object scratch hash request (nativeSetRegistryReceiver held table before) receiver
  have actual : SourceGraphSetStep 16 hash nativeSetHashWord64 objectValue event graph next (sourceSetMethodFailed true (nativeSetAddReferenceOutcome disposition)) :=
    .call graph role node object record sourceRequest before result.state (nativeSetAddReferenceOutcome disposition) cost reference found completed keyMatches source
  have heldBinding : NativeGraphSetBinding held graph := binding
  have clientBinding := nativeGraphSetBinding_write held graph heldBinding object record sourceRequest before (nativeSetAddReferenceOutcome disposition) result cost
  have finalBinding : NativeGraphSetBinding after next := by
    intro peer observedRecord postFound
    obtain ⟨peerTable, post⟩ := clientBinding peer observedRecord postFound
    exact ⟨peerTable, by rw [records]; exact post⟩
  exact ⟨next, event, actual, finalBinding, rfl⟩

theorem nativeGraphAddReference_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (registry : NativeSetRegistry V) (graph : SourceGraphSetState V)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) (role : Bool) (node query : V) (identity count : Nat)
    (malloc : NativeSetReceiverState V → Nat → Option Nat) (valid : NativeSetReceiverRequestValid dummy objectValue hash ⟨true, query, identity, malloc⟩)
    (registered : ∃ object, graph.refs role node = some object)
    (owned : NativeWordOwns registry.allocations (nativeReferenceCountBuffer identity)) (observed : registry.heap identity = some count)
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (protectedView : NativeSetRegistryViewProtected scratch registry (nativeReferenceCountBuffer identity)) :
    ∃ object disposition after next event cost acquireEvents suffix,
      graph.refs role node = some object ∧
      NativeSetRegistryAddReferenceRun dummy objectValue scratch hash registry object query identity count malloc disposition after cost acquireEvents suffix ∧
      SourceGraphSetStep 16 hash nativeSetHashWord64 objectValue event graph next (sourceSetMethodFailed true (nativeSetAddReferenceOutcome disposition)) ∧
      NativeGraphSetBinding after next ∧ next.refs = graph.refs ∧
      NativeWordOwns after.allocations (nativeReferenceCountBuffer identity) ∧ after.heap identity = some (nativeSetAddReferenceCount count disposition) ∧
      (disposition ≠ .allocationFailure → NativeGraphClientReady dummy objectValue scratch hash after next) := by
  obtain ⟨object, reference⟩ := registered
  obtain ⟨record, found⟩ := ready.graphValid.2.1 role node object reference
  obtain ⟨before, completed⟩ := ready.graphReady object record found
  obtain ⟨table, observedTable⟩ := ready.binding object record found
  have present : registry.records object = some (table, before) := by simpa only [completed, sourceSetStoredReturned] using observedTable
  obtain ⟨disposition, after, cost, acquireEvents, suffix, actual⟩ := nativeSetRegistryAddReferenceRun_exists dummy dummyPositive dummyBound objectValue scratch hash registry ready.receivers
    object table before present query identity count malloc valid owned observed positive bounded protectedView
  obtain ⟨next, event, source, binding, refs⟩ := nativeSetRegistryAddReferenceRun_graph_step dummy objectValue scratch hash registry graph ready.binding role node object reference record found before completed
    query identity count malloc valid.entry.2.2.2.1 actual
  have result := nativeSetRegistryAddReferenceRun_reference_effect dummy objectValue scratch hash registry object query identity count malloc actual protectedView
  refine ⟨object, disposition, after, next, event, cost, acquireEvents, suffix, reference, actual, source, binding, refs, result.1, result.2.1, ?_⟩
  intro normal
  have receivers := nativeSetRegistryAddReferenceRun_normal_ready dummy objectValue scratch hash registry ready.receivers ready.allocations ready.heap object query identity count malloc actual protectedView normal
  obtain ⟨heldHeap, clientResult, acquire, call, records, allocations⟩ := nativeSetRegistryAddReferenceRun_client dummy objectValue scratch hash registry object query identity count malloc actual
  have presentAfter : after.records object = some (clientResult.destination, clientResult.state) := by rw [records]; exact nativeSetRegistryWrite_self _ object clientResult
  have current := receivers.fields object clientResult.destination clientResult.state presentAfter
  have ok : sourceSetMethodFailed true (nativeSetAddReferenceOutcome disposition) = false := by
    cases disposition with
    | existing | inserted => rfl
    | allocationFailure => exact False.elim (normal rfl)
  exact ⟨current.allocationsValid, current.heapValid, current.ranges.2.1, receivers,
    sourceGraphSetStep_valid 16 (by decide) hash nativeSetHashWord64 objectValue source ready.graphValid,
    sourceGraphSetStep_ready 16 hash nativeSetHashWord64 objectValue source ok ready.graphReady, binding⟩

theorem nativeGraphAddReference_byte_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (registry : NativeSetRegistry V) (graph : SourceGraphSetState V)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) (role : Bool) (node query : V) (identity count : Nat)
    (malloc : NativeSetReceiverState V → Nat → Option Nat) (valid : NativeSetReceiverRequestValid dummy objectValue hash ⟨true, query, identity, malloc⟩)
    (registered : ∃ object, graph.refs role node = some object)
    (owned : NativeWordOwns registry.allocations (nativeReferenceCountBuffer identity)) (observed : registry.heap identity = some count)
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (protectedView : NativeSetRegistryViewProtected scratch registry (nativeReferenceCountBuffer identity))
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (matching : registry.heap = nativeAlignedByteWordHeap heap) :
    ∃ object disposition after next event cost acquireEvents suffix afterHeap byteEvents,
      graph.refs role node = some object ∧
      NativeSetRegistryAddReferenceRun dummy objectValue scratch hash registry object query identity count malloc disposition after cost acquireEvents suffix ∧
      SourceGraphSetStep 16 hash nativeSetHashWord64 objectValue event graph next (sourceSetMethodFailed true (nativeSetAddReferenceOutcome disposition)) ∧
      NativeGraphSetBinding after next ∧ next.refs = graph.refs ∧
      NativeWordOwns after.allocations (nativeReferenceCountBuffer identity) ∧ after.heap identity = some (nativeSetAddReferenceCount count disposition) ∧
      NativeByteLibraryLifetimeRun registry.allocations heap byteEvents after.allocations afterHeap ∧ nativeAlignedByteWordHeap afterHeap = after.heap ∧
      (disposition ≠ .allocationFailure → NativeGraphClientReady dummy objectValue scratch hash after next) := by
  obtain ⟨object, disposition, after, next, event, cost, acquireEvents, suffix, reference, actual, source, binding, refs, counterOwned, counterValue, normalReady⟩ :=
    nativeGraphAddReference_exists dummy dummyPositive dummyBound objectValue scratch hash registry graph ready role node query identity count malloc valid registered owned observed positive bounded protectedView
  obtain ⟨afterHeap, byteEvents, finalMatching, memory⟩ := nativeSetRegistryAddReferenceRun_byte_lifetime dummy objectValue scratch hash registry object query identity count malloc actual ready.allocations heap heapValid matching
  exact ⟨object, disposition, after, next, event, cost, acquireEvents, suffix, afterHeap, byteEvents, reference, actual, source, binding, refs, counterOwned, counterValue, memory, finalMatching, normalReady⟩

end LNF.Reducible
