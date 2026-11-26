module

public import LNF.Reducible.SourceNativeSetIteratorPost
import LNF.Reducible.SourceNativeGraphNextFrame

public section

/-! Every actual finite field row retains shared binding/separation and owned
iterator words. Normal completion derives detached zero-len fields and full
current readiness. Failed add retains its actual fields and partial result. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure NativeGraphIteratorRowPost (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (iterator object table : Nat) (state : SourceSetStoredState V) (registry : NativeSetRegistry V) (graph : SourceGraphSetState V)
    (fields : NativeSetIteratorFields) (failed : Bool) : Prop where
  binding : NativeGraphSetBinding registry graph
  separated : NativeSetRegistrySeparated scratch registry
  present : registry.records object = some (table, state)
  owned : NativeWordOwns registry.allocations (nativeSetIteratorBuffer iterator)
  protectedIterator : NativeSetIteratorProtected scratch registry iterator
  words : NativeSetIteratorWords registry.heap iterator fields
  normal : failed = false → NativeGraphClientReady dummy objectValue scratch hash registry graph ∧
    fields.setPointer = 0 ∧ fields.position = state.array.entries.length + 1 ∧ fields.lengthHint = 0 ∧ fields.used = state.metadata.used

theorem nativeGraphIteratorRowRun_post (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    NativeGraphClientReady dummy objectValue scratch hash registry graph → graph.refs true source = some object → registry.records object = some (table, state) →
      NativeWordOwns registry.allocations (nativeSetIteratorBuffer iterator) → NativeSetIteratorProtected scratch registry iterator →
      NativeSetIteratorCursor registry.heap dummy objectValue iterator object table state fields entries →
      NativeGraphIteratorRowPost dummy objectValue scratch hash iterator object table state after result resultFields failed := by
  induction run with
  | done entries fields registry graph afterHeap resultFields reads found scan =>
    intro ready reference present owned protectedIterator cursor
    have receiver := ready.receivers.fields object table state present
    have positive := (nativeWordOwns_valid registry.allocations ready.allocations _ receiver.storage.1).1
    have post := nativeSetIteratorCursor_next_post registry.allocations registry.heap iterator object fields dummy dummyPositive objectValue table state entries cursor positive
      receiver.storage.2.1 (protectedIterator object table state present).2.1.symm scan rfl found.symm rfl
    have nextReady := nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready iterator fields table state scan protectedIterator
    exact ⟨nextReady.binding, nextReady.receivers.separated, present, owned, protectedIterator,
      nativeSetIteratorNextRun_fields registry.allocations registry.heap iterator fields dummy objectValue table state scan cursor.words,
      fun _ => ⟨nextReady, post.1 rfl⟩⟩
  | @error entries fields nextFields target registry after graph result afterHeap event reads cost found scan step =>
    intro ready reference present owned protectedIterator cursor
    have receiver := ready.receivers.fields object table state present
    have positive := (nativeWordOwns_valid registry.allocations ready.allocations _ receiver.storage.1).1
    have post := nativeSetIteratorCursor_next_post registry.allocations registry.heap iterator object fields dummy dummyPositive objectValue table state entries cursor positive
      receiver.storage.2.1 (protectedIterator object table state present).2.1.symm scan rfl found.symm rfl
    have nextReady := nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready iterator fields table state scan protectedIterator
    obtain ⟨afterPresent, afterOwned, afterProtected, afterCursor⟩ := nativeGraphPredCallStep_iterator_cursor dummy objectValue scratch hash source target identity (malloc target)
      step nextReady iterator object table state reference present owned protectedIterator nextFields _ (post.2 target rfl)
    have preserved := nativeGraphCallStep_preserves dummy objectValue scratch hash step nextReady.receivers nextReady.binding
    exact ⟨preserved.1, preserved.2.1, afterPresent, afterOwned, afterProtected, afterCursor.words, by intro impossible; cases impossible⟩
  | @next entries fields nextFields resultFields target registry middle after graph nextGraph result afterHeap event events failed reads more inspected cost costs found scan step tail ih =>
    intro ready reference present owned protectedIterator cursor
    have receiver := ready.receivers.fields object table state present
    have positive := (nativeWordOwns_valid registry.allocations ready.allocations _ receiver.storage.1).1
    have post := nativeSetIteratorCursor_next_post registry.allocations registry.heap iterator object fields dummy dummyPositive objectValue table state entries cursor positive
      receiver.storage.2.1 (protectedIterator object table state present).2.1.symm scan rfl found.symm rfl
    have nextReady := nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready iterator fields table state scan protectedIterator
    obtain ⟨middlePresent, middleOwned, middleProtected, middleCursor⟩ := nativeGraphPredCallStep_iterator_cursor dummy objectValue scratch hash source target identity (malloc target)
      step nextReady iterator object table state reference present owned protectedIterator nextFields _ (post.2 target rfl)
    have middleReady := nativeGraphCallStep_client_ready dummy objectValue scratch hash step rfl nextReady
    have preserved := nativeGraphCallStep_preserves dummy objectValue scratch hash step nextReady.receivers nextReady.binding
    have middleReference : nextGraph.refs true source = some object := by rw [preserved.2.2.2.2]; exact reference
    exact ih middleReady middleReference middlePresent middleOwned middleProtected middleCursor

theorem nativeGraphIteratorRowRun_event_bound (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    (reads.map List.length).sum ≤ 2 * inspected + 10 * reads.length := by
  induction run with
  | done entries fields registry graph afterHeap resultFields reads found scan =>
    simpa using nativeSetIteratorNextRun_event_bound registry.allocations registry.heap iterator fields dummy objectValue table state scan
  | @error entries fields nextFields target registry after graph result afterHeap event reads cost found scan step =>
    simpa using nativeSetIteratorNextRun_event_bound registry.allocations registry.heap iterator fields dummy objectValue table state scan
  | next found scan step tail ih =>
    have first := nativeSetIteratorNextRun_event_bound _ _ iterator _ dummy objectValue table state scan
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

end LNF.Reducible
