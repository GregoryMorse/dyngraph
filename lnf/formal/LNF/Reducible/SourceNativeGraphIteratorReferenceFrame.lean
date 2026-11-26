module

public import LNF.Reducible.SourceNativeSetIteratorAcquire
import LNF.Reducible.SourceNativeGraphNextFrame
import LNF.Reducible.SourceNativeGraphNextNested

public section

/-! Actual field rows preserve the outgoing object's words, including its
newly acquired reference count. Failed add retains an attached set pointer;
normal exhaustion has already derived NULL. These are the SAME client rows,
not assumed final counts or frames. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem nativeSetIteratorInitialWords_cursor (dummy : Nat) (objectValue : Nat → V) (scratch : Nat)
    (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object table : Nat) (state : SourceSetStoredState V)
    (ready : NativeSetReceiverReady dummy objectValue object scratch ⟨allocations, heap, table, state⟩)
    (words : NativeSetIteratorWords heap iterator (nativeSetIteratorInitialFields object state.metadata.used)) :
    NativeSetIteratorCursor heap dummy objectValue iterator object table state (nativeSetIteratorInitialFields object state.metadata.used) state.array.entries := by
  have used := congrArg PythonSetMetadata.used ready.countMatch
  refine ⟨words, rfl, rfl, by simp [nativeSetIteratorInitialFields], ?_, ?_⟩
  · exact nativeSetTableWords_key_suffix heap ready.heapValid dummy objectValue table state.array.entries ready.represented.2.2.2.2.1
  · simpa only [nativeSetIteratorInitialFields, sourceSetProbeMetadata, sourceSetProbeKeys] using used

theorem nativeGraphIteratorRowRun_outgoing_words (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    NativeGraphClientReady dummy objectValue scratch hash registry graph → graph.refs true source = some object → registry.records object = some (table, state) →
      nativeSetIteratorBuffer iterator ∈ registry.allocations → NativeSetIteratorProtected scratch registry iterator →
      ∀ address, NativeWordMember (nativeSetObjectBuffer object) address → after.heap address = registry.heap address := by
  induction run with
  | done entries fields registry graph afterHeap resultFields reads found scan =>
    intro ready reference present live protectedIterator address member
    exact nativeSetIteratorNextRun_frame registry.allocations registry.heap iterator fields dummy objectValue table state scan _ (protectedIterator object table state present).1.symm address member
  | @error entries fields nextFields target registry after graph result afterHeap event reads cost found scan step =>
    intro ready reference present live protectedIterator address member
    have nextReady := nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready iterator fields table state scan protectedIterator
    have preserved := nativeGraphPredCallStep_outgoing_client_frame dummy objectValue scratch hash source target identity (malloc target) step nextReady object table state reference present
    exact (preserved.2.2.1 address member).trans
      (nativeSetIteratorNextRun_frame registry.allocations registry.heap iterator fields dummy objectValue table state scan _ (protectedIterator object table state present).1.symm address member)
  | @next entries fields nextFields resultFields target registry middle after graph nextGraph result afterHeap event events failed reads more inspected cost costs found scan step tail ih =>
    intro ready reference present live protectedIterator address member
    have nextReady := nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready iterator fields table state scan protectedIterator
    have middleReady := nativeGraphCallStep_client_ready dummy objectValue scratch hash step rfl nextReady
    have preserved := nativeGraphPredCallStep_outgoing_client_frame dummy objectValue scratch hash source target identity (malloc target) step nextReady object table state reference present
    have owners := nativeGraphCallStep_iterator_owner dummy objectValue scratch hash step iterator live protectedIterator
    have refs := nativeGraphCallStep_refs dummy objectValue scratch hash step
    have middleReference : nextGraph.refs true source = some object := by rw [refs]; exact reference
    exact (ih middleReady middleReference preserved.1 owners.1 owners.2 address member).trans
      ((preserved.2.2.1 address member).trans
        (nativeSetIteratorNextRun_frame registry.allocations registry.heap iterator fields dummy objectValue table state scan _ (protectedIterator object table state present).1.symm address member))

theorem nativeGraphIteratorRowRun_failed_pointer (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    failed = true → NativeGraphClientReady dummy objectValue scratch hash registry graph → graph.refs true source = some object → registry.records object = some (table, state) →
      NativeWordOwns registry.allocations (nativeSetIteratorBuffer iterator) → NativeSetIteratorProtected scratch registry iterator →
      NativeSetIteratorCursor registry.heap dummy objectValue iterator object table state fields entries → resultFields.setPointer = object := by
  induction run with
  | done => intro impossible; cases impossible
  | @error entries fields nextFields target registry after graph result afterHeap event reads cost found scan step =>
    intro failed ready reference present owned protectedIterator cursor
    have current := ready.receivers.fields object table state present
    have positive := (nativeWordOwns_valid registry.allocations ready.allocations _ current.storage.1).1
    have post := nativeSetIteratorCursor_next_post registry.allocations registry.heap iterator object fields dummy dummyPositive objectValue table state entries cursor positive
      current.storage.2.1 (protectedIterator object table state present).2.1.symm scan rfl found.symm rfl
    have nextReady := nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready iterator fields table state scan protectedIterator
    have final := nativeGraphPredCallStep_iterator_cursor dummy objectValue scratch hash source target identity (malloc target) step nextReady iterator object table state reference present owned protectedIterator nextFields _ (post.2 target rfl)
    exact final.2.2.2.setPointer
  | @next entries fields nextFields resultFields target registry middle after graph nextGraph result afterHeap event events failed reads more inspected cost costs found scan step tail ih =>
    intro failure ready reference present owned protectedIterator cursor
    have current := ready.receivers.fields object table state present
    have positive := (nativeWordOwns_valid registry.allocations ready.allocations _ current.storage.1).1
    have post := nativeSetIteratorCursor_next_post registry.allocations registry.heap iterator object fields dummy dummyPositive objectValue table state entries cursor positive
      current.storage.2.1 (protectedIterator object table state present).2.1.symm scan rfl found.symm rfl
    have nextReady := nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready iterator fields table state scan protectedIterator
    obtain ⟨middlePresent, middleOwned, middleProtected, middleCursor⟩ := nativeGraphPredCallStep_iterator_cursor dummy objectValue scratch hash source target identity (malloc target)
      step nextReady iterator object table state reference present owned protectedIterator nextFields _ (post.2 target rfl)
    have middleReady := nativeGraphCallStep_client_ready dummy objectValue scratch hash step rfl nextReady
    have refs := nativeGraphCallStep_refs dummy objectValue scratch hash step
    have middleReference : nextGraph.refs true source = some object := by rw [refs]; exact reference
    exact ih failure middleReady middleReference middlePresent middleOwned middleProtected middleCursor

theorem nativeGraphIteratorRowRun_outgoing_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    NativeGraphClientReady dummy objectValue scratch hash registry graph → graph.refs true source = some object → registry.records object = some (table, state) →
      nativeSetIteratorBuffer iterator ∈ registry.allocations → NativeSetIteratorProtected scratch registry iterator →
      NativeSetReceiverReady dummy objectValue object scratch (nativeSetRegistryReceiver after table state) := by
  induction run with
  | done entries fields registry graph afterHeap resultFields reads found scan =>
    intro ready reference present live protectedIterator
    exact (nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready iterator fields table state scan protectedIterator).receivers.fields object table state present
  | @error entries fields nextFields target registry after graph result afterHeap event reads cost found scan step =>
    intro ready reference present live protectedIterator
    have nextReady := nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready iterator fields table state scan protectedIterator
    exact (nativeGraphPredCallStep_outgoing_client_frame dummy objectValue scratch hash source target identity (malloc target) step nextReady object table state reference present).2.1
  | @next entries fields nextFields resultFields target registry middle after graph nextGraph result afterHeap event events failed reads more inspected cost costs found scan step tail ih =>
    intro ready reference present live protectedIterator
    have nextReady := nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready iterator fields table state scan protectedIterator
    have middleReady := nativeGraphCallStep_client_ready dummy objectValue scratch hash step rfl nextReady
    have preserved := nativeGraphPredCallStep_outgoing_client_frame dummy objectValue scratch hash source target identity (malloc target) step nextReady object table state reference present
    have owners := nativeGraphCallStep_iterator_owner dummy objectValue scratch hash step iterator live protectedIterator
    have refs := nativeGraphCallStep_refs dummy objectValue scratch hash step
    have middleReference : nextGraph.refs true source = some object := by rw [refs]; exact reference
    exact ih middleReady middleReference preserved.1 owners.1 owners.2

end LNF.Reducible
