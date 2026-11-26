module

public import LNF.Reducible.SourceNativeGraphNextFrame
import LNF.Reducible.SourceGraphPredRowIterator
public import LNF.Reducible.SourceNativeSetNextKey

public section

/-! Actual current used/table/mask reads and key-loop scans interleave with
SAME native pred adds. Failure stops before a later scan. Ghost suffixes denote
physical cursor intervals; they do not replace the runtime array iteration.
Iterator-object fields/creation/refcounts and dictionary implementation stay
open, as do compiler/machine interpretations of source word-read charges. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def nativeSetNextHeaderEvents (object table : Nat) (state : SourceSetStoredState V) : List NativeOwnedMemoryEvent :=
  [.read (nativeSetHeaderBuffer object) 3 state.metadata.used,
    .read (nativeSetHeaderBuffer object) 5 table,
    .read (nativeSetHeaderBuffer object) 4 (state.metadata.capacity - 1)]

omit [DecidableEq V] in
theorem nativeSetNextHeaderEvents_run (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat)
    (receiver : NativeSetReceiverState V) (ready : NativeSetReceiverReady dummy objectValue object scratch receiver) :
    NativeOwnedMemoryRun receiver.allocations (nativeSetNextHeaderEvents object receiver.table receiver.state) receiver.heap receiver.heap :=
  .next (.read (nativeSetStoredWords_read_used _ _ dummy objectValue object _ _ ready.represented ready.storage))
    (.next (.read (nativeSetStoredWords_read_table _ _ dummy objectValue object _ _ ready.represented ready.storage))
      (.next (.read (nativeSetStoredWords_read_mask _ _ dummy objectValue object _ _ ready.represented ready.storage)) (.done _)))

@[expose] def NativeSetNextChunk (dummy : Nat) (objectValue : Nat → V) (object : Nat) (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (table : Nat) (state : SourceSetStoredState V) (position : Nat) (key : Option V) (reads : List NativeOwnedMemoryEvent) (inspected : Nat) : Prop :=
  NativeOwnedMemoryRun allocations (nativeSetNextHeaderEvents object table state) heap heap ∧
    NativeSetNextKeyLoop allocations heap dummy objectValue table state.array.entries.length position key reads inspected

@[expose] def nativeGraphNextRowRequests (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat)
    (targets : List V) : List (NativeGraphCallRequest V) :=
  targets.map fun target => ⟨false, target, ⟨true, source, identity, malloc target⟩⟩

inductive NativeGraphNextRowRun (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (outgoing table : Nat) (state : SourceSetStoredState V) :
    List (PythonSetProbeEntry V) → Nat → NativeSetRegistry V → SourceGraphSetState V → List (SourceGraphSetEvent V) →
      NativeSetRegistry V → SourceGraphSetState V → Bool → Nat → Nat → List (List NativeOwnedMemoryEvent) → List SourceSetCallCost → Prop where
  | done (entries : List (PythonSetProbeEntry V)) (position : Nat) (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (reads : List NativeOwnedMemoryEvent) :
      (pythonSetNextScan (entries.map sourceSetProbeSlot)).key = none →
      NativeSetNextChunk dummy objectValue outgoing registry.allocations registry.heap table state position none reads (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected →
      NativeGraphNextRowRun dummy objectValue scratch hash source identity malloc outgoing table state entries position registry graph [] registry graph false
        (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected 1 [reads] []
  | next {entries : List (PythonSetProbeEntry V)} {position : Nat} {target : V} {registry middle after : NativeSetRegistry V}
      {graph next result : SourceGraphSetState V} {event : SourceGraphSetEvent V} {events : List (SourceGraphSetEvent V)} {failed : Bool}
      {reads : List NativeOwnedMemoryEvent} {more : List (List NativeOwnedMemoryEvent)} {inspected calls : Nat} {cost : SourceSetCallCost} {costs : List SourceSetCallCost} :
      (pythonSetNextScan (entries.map sourceSetProbeSlot)).key = some target →
      NativeSetNextChunk dummy objectValue outgoing registry.allocations registry.heap table state position (some target) reads (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected →
      NativeGraphCallStep dummy objectValue scratch hash ⟨false, target, ⟨true, source, identity, malloc target⟩⟩ registry graph middle next event false cost →
      NativeGraphNextRowRun dummy objectValue scratch hash source identity malloc outgoing table state
        (entries.drop (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected) (position + (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected)
        middle next events after result failed inspected calls more costs →
      NativeGraphNextRowRun dummy objectValue scratch hash source identity malloc outgoing table state entries position registry graph (event :: events) after result failed
        ((pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected + inspected) (calls + 1) (reads :: more) (cost :: costs)
  | error {entries : List (PythonSetProbeEntry V)} {position : Nat} {target : V} {registry after : NativeSetRegistry V}
      {graph result : SourceGraphSetState V} {event : SourceGraphSetEvent V} {reads : List NativeOwnedMemoryEvent} {cost : SourceSetCallCost} :
      (pythonSetNextScan (entries.map sourceSetProbeSlot)).key = some target →
      NativeSetNextChunk dummy objectValue outgoing registry.allocations registry.heap table state position (some target) reads (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected →
      NativeGraphCallStep dummy objectValue scratch hash ⟨false, target, ⟨true, source, identity, malloc target⟩⟩ registry graph after result event true cost →
      NativeGraphNextRowRun dummy objectValue scratch hash source identity malloc outgoing table state entries position registry graph [event] after result true
        (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected 1 [reads] [cost]

theorem nativeGraphNextRowRun_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (source : V) (identity : Nat)
    (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (outgoing table : Nat) (state : SourceSetStoredState V)
    (entries : List (PythonSetProbeEntry V)) (position : Nat)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (reference : graph.refs true source = some outgoing) (present : registry.records outgoing = some (table, state))
    (ending : position + entries.length = state.array.entries.length)
    (represented : NativeSetKeySuffix registry.heap dummy objectValue table position entries)
    (valid : ∀ target, target ∈ pythonSetKeys (entries.map sourceSetProbeSlot) → NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity, malloc target⟩)
    (registered : ∀ target, target ∈ pythonSetKeys (entries.map sourceSetProbeSlot) → ∃ object, graph.refs false target = some object) :
    ∃ events after result failed inspected calls reads costs,
      NativeGraphNextRowRun dummy objectValue scratch hash source identity malloc outgoing table state entries position registry graph events after result failed inspected calls reads costs := by
  generalize sizeEq : entries.length = size
  induction size using Nat.strongRecOn generalizing entries position registry graph with
  | ind size ih =>
    have outgoingReady := ready.receivers.fields outgoing table state present
    obtain ⟨reads, scan, suffix⟩ := nativeSetNextKeyLoop_exists registry.allocations registry.heap dummy dummyPositive objectValue table _ position entries
      outgoingReady.storage.2.1 ending represented
    have headers := nativeSetNextHeaderEvents_run dummy objectValue outgoing scratch _ outgoingReady
    cases found : (pythonSetNextScan (entries.map sourceSetProbeSlot)).key with
    | none =>
      rw [found] at scan
      exact ⟨[], registry, graph, false, _, 1, [reads], [], .done entries position registry graph reads found ⟨headers, scan⟩⟩
    | some target =>
      rw [found] at scan
      have keys := sourceGraphSetNext_keys (entries.map sourceSetProbeSlot) target found
      rw [nativeSetNextScan_remaining_drop] at keys
      obtain ⟨middle, next, event, failed, cost, step⟩ := nativeGraphCallStep_exists dummy dummyPositive dummyBound objectValue scratch hash
        ⟨false, target, ⟨true, source, identity, malloc target⟩⟩ (valid target (by rw [keys]; exact List.mem_cons_self))
        registry ready.receivers graph ready.graphValid.2.1 ready.graphReady ready.binding (registered target (by rw [keys]; exact List.mem_cons_self))
      cases failed with
      | true => exact ⟨[event], middle, next, true, _, 1, [reads], [cost], .error found ⟨headers, scan⟩ step⟩
      | false =>
        have nextReady := nativeGraphCallStep_client_ready dummy objectValue scratch hash step rfl ready
        obtain ⟨nextPresent, peerReady, objectFrame, tableFrame⟩ := nativeGraphPredCallStep_outgoing_client_frame dummy objectValue scratch hash source target identity (malloc target)
          step ready outgoing table state reference present
        have fields := nativeGraphCallStep_preserves dummy objectValue scratch hash step ready.receivers ready.binding
        have nextReference : next.refs true source = some outgoing := by rw [fields.2.2.2.2]; exact reference
        have nextEnding := nativeSetNextScan_suffix_end entries position _ ending
        have nextSuffix := nativeSetKeySuffix_frame registry.heap middle.heap dummy objectValue table state.array.entries.length _ _ suffix
          (by omega) tableFrame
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
            ∃ object, next.refs false target = some object := by
          intro later included
          obtain ⟨object, ref⟩ := registered later (by rw [keys]; exact List.mem_cons_of_mem target included)
          exact ⟨object, by rw [fields.2.2.2.2]; exact ref⟩
        obtain ⟨events, after, result, failed, inspected, calls, more, costs, tail⟩ := ih _ smaller _ _ middle next nextReady nextReference nextPresent nextEnding nextSuffix
          remainingValid remainingRegistered rfl
        exact ⟨event :: events, after, result, failed, _, calls + 1, reads :: more, cost :: costs, .next found ⟨headers, scan⟩ step tail⟩

end LNF.Reducible
