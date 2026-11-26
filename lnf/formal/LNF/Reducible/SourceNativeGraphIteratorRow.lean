module

public import LNF.Reducible.SourceNativeGraphIteratorFrame
import LNF.Reducible.SourceGraphPredRowIterator
import LNF.Reducible.SourceNativeGraphNextFrame

public section

/-! Finite stable outgoing rows execute literal iterator fields before each
SAME pred call, on the shared current heap. Failed add retains its write and
stops before another next. Physical suffixes are proof indices, not runtime
lists. Creation, refcount, GC and dictionary boundaries retain their scope. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeGraphIteratorRowRun (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat)
    (iterator object table : Nat) (state : SourceSetStoredState V) :
    List (PythonSetProbeEntry V) → NativeSetIteratorFields → NativeSetRegistry V → SourceGraphSetState V →
      List (SourceGraphSetEvent V) → NativeSetRegistry V → SourceGraphSetState V → NativeSetIteratorFields →
      Bool → Nat → List (List NativeOwnedMemoryEvent) → List SourceSetCallCost → Prop where
  | done (entries : List (PythonSetProbeEntry V)) (fields : NativeSetIteratorFields) (registry : NativeSetRegistry V)
      (graph : SourceGraphSetState V) (afterHeap : NativeWordHeap) (resultFields : NativeSetIteratorFields) (reads : List NativeOwnedMemoryEvent) :
      (pythonSetNextScan (entries.map sourceSetProbeSlot)).key = none →
      NativeSetIteratorNextRun registry.allocations registry.heap iterator fields dummy objectValue table state none false afterHeap resultFields reads
        (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected →
      NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph []
        (nativeSetIteratorAfterRegistry registry afterHeap) graph resultFields false (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected [reads] []
  | next {entries : List (PythonSetProbeEntry V)} {fields nextFields resultFields : NativeSetIteratorFields} {target : V}
      {registry middle after : NativeSetRegistry V} {graph nextGraph result : SourceGraphSetState V} {afterHeap : NativeWordHeap}
      {event : SourceGraphSetEvent V} {events : List (SourceGraphSetEvent V)} {failed : Bool}
      {reads : List NativeOwnedMemoryEvent} {more : List (List NativeOwnedMemoryEvent)} {inspected : Nat} {cost : SourceSetCallCost} {costs : List SourceSetCallCost} :
      (pythonSetNextScan (entries.map sourceSetProbeSlot)).key = some target →
      NativeSetIteratorNextRun registry.allocations registry.heap iterator fields dummy objectValue table state (some target) false afterHeap nextFields reads
        (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected →
      NativeGraphCallStep dummy objectValue scratch hash ⟨false, target, ⟨true, source, identity, malloc target⟩⟩
        (nativeSetIteratorAfterRegistry registry afterHeap) graph middle nextGraph event false cost →
      NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state
        (entries.drop (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected) nextFields middle nextGraph events after result resultFields failed inspected more costs →
      NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph (event :: events)
        after result resultFields failed ((pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected + inspected) (reads :: more) (cost :: costs)
  | error {entries : List (PythonSetProbeEntry V)} {fields nextFields : NativeSetIteratorFields} {target : V}
      {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {afterHeap : NativeWordHeap}
      {event : SourceGraphSetEvent V} {reads : List NativeOwnedMemoryEvent} {cost : SourceSetCallCost} :
      (pythonSetNextScan (entries.map sourceSetProbeSlot)).key = some target →
      NativeSetIteratorNextRun registry.allocations registry.heap iterator fields dummy objectValue table state (some target) false afterHeap nextFields reads
        (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected →
      NativeGraphCallStep dummy objectValue scratch hash ⟨false, target, ⟨true, source, identity, malloc target⟩⟩
        (nativeSetIteratorAfterRegistry registry afterHeap) graph after result event true cost →
      NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph [event]
        after result nextFields true (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected [reads] [cost]

theorem nativeGraphIteratorRowRun_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (source : V) (identity : Nat)
    (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    (entries : List (PythonSetProbeEntry V)) (fields : NativeSetIteratorFields)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (reference : graph.refs true source = some object) (present : registry.records object = some (table, state))
    (owned : NativeWordOwns registry.allocations (nativeSetIteratorBuffer iterator)) (protectedIterator : NativeSetIteratorProtected scratch registry iterator)
    (cursor : NativeSetIteratorCursor registry.heap dummy objectValue iterator object table state fields entries)
    (valid : ∀ target, target ∈ pythonSetKeys (entries.map sourceSetProbeSlot) → NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity, malloc target⟩)
    (registered : ∀ target, target ∈ pythonSetKeys (entries.map sourceSetProbeSlot) → ∃ receiver, graph.refs false target = some receiver) :
    ∃ events after result resultFields failed inspected reads costs,
      NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph
        events after result resultFields failed inspected reads costs := by
  generalize sizeEq : entries.length = size
  induction size using Nat.strongRecOn generalizing entries fields registry graph with
  | ind size ih =>
    obtain ⟨afterHeap, nextFields, reads, scan, nextReady, nextWords, exhausted, yielded⟩ := nativeGraphIteratorNext_exists dummy dummyPositive objectValue scratch hash
      registry graph ready iterator object table state present owned protectedIterator fields entries cursor
    cases found : (pythonSetNextScan (entries.map sourceSetProbeSlot)).key with
    | none =>
      rw [found] at scan
      exact ⟨[], _, graph, nextFields, false, _, [reads], [], .done entries fields registry graph afterHeap nextFields reads found scan⟩
    | some target =>
      rw [found] at scan
      have keys := sourceGraphSetNext_keys (entries.map sourceSetProbeSlot) target found
      rw [nativeSetNextScan_remaining_drop] at keys
      obtain ⟨middle, nextGraph, event, failed, cost, step⟩ := nativeGraphCallStep_exists dummy dummyPositive dummyBound objectValue scratch hash
        ⟨false, target, ⟨true, source, identity, malloc target⟩⟩ (valid target (by rw [keys]; exact List.mem_cons_self))
        (nativeSetIteratorAfterRegistry registry afterHeap) nextReady.receivers graph nextReady.graphValid.2.1 nextReady.graphReady nextReady.binding
        (registered target (by rw [keys]; exact List.mem_cons_self))
      cases failed with
      | true => exact ⟨[event], middle, nextGraph, nextFields, true, _, [reads], [cost], .error found scan step⟩
      | false =>
        have middleReady := nativeGraphCallStep_client_ready dummy objectValue scratch hash step rfl nextReady
        obtain ⟨middlePresent, middleOwned, middleProtected, middleCursor⟩ := nativeGraphPredCallStep_iterator_cursor dummy objectValue scratch hash source target identity (malloc target)
          step nextReady iterator object table state reference present owned protectedIterator nextFields _ (yielded target found)
        have preserved := nativeGraphCallStep_preserves dummy objectValue scratch hash step nextReady.receivers nextReady.binding
        have middleReference : nextGraph.refs true source = some object := by rw [preserved.2.2.2.2]; exact reference
        have smaller : (entries.drop (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected).length < size := by
          have strict := sourceGraphSetNext_remaining_lt (entries.map sourceSetProbeSlot) target found
          rw [nativeSetNextScan_remaining_drop] at strict
          simp only [List.length_map] at strict
          omega
        have remainingValid : ∀ target, target ∈ pythonSetKeys ((entries.drop (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected).map sourceSetProbeSlot) →
            NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity, malloc target⟩ := by
          intro later included
          exact valid later (by rw [keys]; exact List.mem_cons_of_mem target included)
        have remainingRegistered : ∀ target, target ∈ pythonSetKeys ((entries.drop (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected).map sourceSetProbeSlot) →
            ∃ receiver, nextGraph.refs false target = some receiver := by
          intro later included
          obtain ⟨receiver, ref⟩ := registered later (by rw [keys]; exact List.mem_cons_of_mem target included)
          exact ⟨receiver, by rw [preserved.2.2.2.2]; exact ref⟩
        obtain ⟨events, after, result, resultFields, failed, inspected, more, costs, tail⟩ := ih _ smaller _ nextFields middle nextGraph middleReady
          middleReference middlePresent middleOwned middleProtected middleCursor remainingValid remainingRegistered rfl
        exact ⟨event :: events, after, result, resultFields, failed, _, reads :: more, cost :: costs, .next found scan step tail⟩

end LNF.Reducible
