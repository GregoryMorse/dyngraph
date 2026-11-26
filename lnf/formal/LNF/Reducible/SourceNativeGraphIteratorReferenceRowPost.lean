module

public import LNF.Reducible.SourceNativeGraphIteratorReferenceRow

public section

/-! Every actual acquisition/row/exit packet restores the pre-acquisition
set counter and retires its client iterator lease, on normal and failed-add
exits. Source projection and normal predecessor membership use that SAME row.
No final count, accepted row, cost envelope or type callback is assumed. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGraphIteratorReferenceRowRun_post (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V) (count : Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {referenceEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorReferenceRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state count registry graph answer events after result failed slots reads costs referenceEvents)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) (reference : graph.refs true source = some object)
    (present : registry.records object = some (table, state)) (observed : registry.heap object = some count) :
    NativeGraphSetBinding after result ∧ NativeSetRegistrySeparated scratch after ∧ after.heap object = some count ∧
      (∀ iterator, answer = some iterator → ¬ NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator)) ∧
      (failed = false → NativeGraphClientReady dummy objectValue scratch hash after result) := by
  cases run with
  | allocationError => exact ⟨ready.binding, ready.receivers.separated, observed, (by intro iterator impossible; cases impossible), (by intro impossible; cases impossible)⟩
  | @completed acquired body after graph result iterator fields events failed slots reads costs acquireEvents exitEvents acquisition row exit =>
    have acquiredPost := nativeSetIteratorAcquireRun_post dummy objectValue scratch hash registry graph ready object table count state present iteratorMalloc acquisition
    have initial := acquiredPost.2 iterator rfl
    have acquiredRecords := (nativeSetIteratorAcquireRun_prefix iteratorMalloc object state.metadata.used count acquisition).1
    have acquiredPresent : acquired.records object = some (table, state) := by rw [acquiredRecords]; exact present
    have live := nativeSetIteratorAcquireRun_owner iteratorMalloc object state.metadata.used count iterator acquisition
    have owned : NativeWordOwns acquired.allocations (nativeSetIteratorBuffer iterator) := ⟨_, live, nativeWordSubview_refl _⟩
    have cursor := nativeSetIteratorInitialWords_cursor dummy objectValue scratch acquired.allocations acquired.heap iterator object table state
      (acquiredPost.1.receivers.fields object table state acquiredPresent) initial.1
    have payload := nativeGraphIteratorRowRun_post dummy dummyPositive objectValue scratch hash source identity malloc iterator object table state row
      acquiredPost.1 reference acquiredPresent owned initial.2.2 cursor
    have valid := nativeGraphIteratorRowRun_memory_valid dummy objectValue scratch hash source identity malloc iterator object table state row acquiredPost.1.allocations acquiredPost.1.heap
    have retained := nativeSetIteratorReferenceExitRun_retained body iterator object count fields exit valid.1
      (payload.protectedIterator object table state payload.present).1.symm
    have normal := fun ok => nativeSetIteratorReferenceExitRun_ready dummy objectValue scratch hash body result (payload.normal ok).1
      iterator object table count state payload.present fields exit payload.protectedIterator
    cases exit
    · exact ⟨payload.binding, payload.separated, retained.1, (by intro other same; cases same; exact retained.2), normal⟩
    · exact ⟨payload.binding, payload.separated, retained.1, (by intro other same; cases same; exact retained.2), normal⟩

theorem nativeGraphIteratorReferenceRowRun_project (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V) (count : Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {referenceEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorReferenceRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state count registry graph answer events after result failed slots reads costs referenceEvents) :
    ∃ methodFailed, (methodFailed = true → failed = true) ∧ SourceGraphSetRun 16 hash nativeSetHashWord64 objectValue events graph result methodFailed := by
  cases run with
  | allocationError => exact ⟨false, (by intro impossible; cases impossible), .done _⟩
  | completed acquisition row exit => exact ⟨_, id, nativeGraphIteratorRowRun_project dummy objectValue scratch hash source identity malloc _ object table state row⟩

theorem nativeGraphIteratorReferenceRowRun_refs (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V) (count : Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {referenceEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorReferenceRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state count registry graph answer events after result failed slots reads costs referenceEvents) :
    result.refs = graph.refs := by
  cases run with
  | allocationError => rfl
  | completed acquisition row exit => exact nativeGraphIteratorRowRun_refs dummy objectValue scratch hash source identity malloc _ object table state row

theorem nativeGraphIteratorReferenceRowRun_outgoing (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V) (count : Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {referenceEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorReferenceRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state count registry graph answer events after result failed slots reads costs referenceEvents)
    (valid : SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph) (node : V) :
    sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord graph true node := by
  cases run with
  | allocationError => rfl
  | completed acquisition row exit => exact nativeGraphIteratorRowRun_outgoing dummy objectValue scratch hash source identity malloc _ object table state row valid node

theorem nativeGraphIteratorReferenceRowRun_membership (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V) (count : Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {referenceEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorReferenceRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state count registry graph answer events after result failed slots reads costs referenceEvents)
    (ok : failed = false) (valid : SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph) (node key : V) :
    key ∈ sourceGraphSetKeys result false node ↔ key ∈ sourceGraphSetKeys graph false node ∨
      (key, node) ∈ (pythonSetKeys (state.array.entries.map sourceSetProbeSlot)).map (fun target => (source, target)) := by
  cases run with
  | allocationError => cases ok
  | completed acquisition row exit => exact nativeGraphIteratorRowRun_membership dummy objectValue scratch hash source identity malloc _ object table state row ok valid node key

theorem nativeGraphIteratorReferenceRowRun_reference_events (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V) (count iterator : Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {referenceEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorReferenceRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state count registry graph (some iterator) events after result failed slots reads costs referenceEvents) :
    referenceEvents =
      [.read (nativeReferenceCountBuffer object) 0 count, .write (.store (nativeReferenceCountBuffer object) 0 (count + 1))] ++
      nativeSetIteratorInit_events iterator object state.metadata.used ++
      (if failed then [.read (nativeSetIteratorBuffer iterator) 2 object, .read (nativeReferenceCountBuffer object) 0 (count + 1), .write (.store (nativeReferenceCountBuffer object) 0 count)]
       else [.read (nativeReferenceCountBuffer object) 0 (count + 1), .write (.store (nativeReferenceCountBuffer object) 0 count), .read (nativeSetIteratorBuffer iterator) 2 0]) := by
  cases run with
  | completed acquisition row exit =>
    rw [nativeSetIteratorAcquireRun_events iteratorMalloc object state.metadata.used count iterator acquisition,
      nativeSetIteratorReferenceExitRun_events _ iterator object count _ exit]

end LNF.Reducible
