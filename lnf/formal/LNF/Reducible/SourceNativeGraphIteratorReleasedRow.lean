module

public import LNF.Reducible.SourceNativeSetIteratorRelease

public section

/-! Each successful iterator payload birth executes the SAME finite row and
client release on normal or failed-add exit. Allocation failure has no payload
read/release. Actual refcount/GC/library effects remain outside this projection. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGraphIteratorRowStart_payload_post (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V) (iterator : Nat) (fields : NativeSetIteratorFields)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowStart dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph (some iterator) events after result (some fields) failed inspected reads costs)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) (reference : graph.refs true source = some object)
    (present : registry.records object = some (table, state)) :
    NativeGraphIteratorRowPost dummy objectValue scratch hash iterator object table state after result fields failed ∧
      nativeSetIteratorBuffer iterator ∈ after.allocations ∧ NativeWordAllocationsValid after.allocations ∧ NativeWordHeapValid after.heap := by
  cases run with
  | created creation row =>
    cases creation with
    | created registry response fresh =>
      have bornReady := nativeSetIteratorBornRegistry_ready dummy objectValue scratch hash registry graph ready iterator object state.metadata.used fresh
      have protectedIterator := nativeSetIteratorBornRegistry_protected dummy objectValue scratch hash registry graph ready iterator object state.metadata.used fresh
      have cursor := nativeSetIteratorCursor_born dummy objectValue scratch hash registry graph ready object table state present iterator fresh
      have post := nativeGraphIteratorRowRun_post dummy dummyPositive objectValue scratch hash source identity malloc iterator object table state row
        bornReady reference present (nativeWordOwns_fresh registry.allocations _) protectedIterator cursor
      have owner := nativeGraphIteratorRowRun_owner dummy objectValue scratch hash source identity malloc iterator object table state row List.mem_cons_self protectedIterator
      have valid := nativeGraphIteratorRowRun_memory_valid dummy objectValue scratch hash source identity malloc iterator object table state row bornReady.allocations bornReady.heap
      exact ⟨post, owner.1, valid⟩

inductive NativeGraphIteratorReleasedRowRun (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat)
    (iteratorMalloc : NativeSetRegistry V → Option Nat) (object table : Nat) (state : SourceSetStoredState V) :
    NativeSetRegistry V → SourceGraphSetState V → Option Nat → List (SourceGraphSetEvent V) → NativeSetRegistry V → SourceGraphSetState V →
      Option NativeSetIteratorFields → Bool → Nat → List (List NativeOwnedMemoryEvent) → List SourceSetCallCost → List NativeOwnedMemoryEvent → Prop where
  | allocationError (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) :
      NativeSetIteratorCreate iteratorMalloc object state.metadata.used registry none registry →
      NativeGraphIteratorReleasedRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph none [] registry graph none true 0 [] [] []
  | released {registry middle after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {iterator : Nat} {fields : NativeSetIteratorFields}
      {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
      {releaseEvents : List NativeOwnedMemoryEvent} :
      NativeGraphIteratorRowStart dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph (some iterator) events middle result (some fields) failed inspected reads costs →
      NativeSetIteratorClientRelease middle iterator fields after releaseEvents →
      NativeGraphIteratorReleasedRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph (some iterator) events after result (some fields) failed inspected reads costs releaseEvents

theorem nativeGraphIteratorReleasedRowRun_exists (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V)
    {registry middle : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {fields : Option NativeSetIteratorFields} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (row : NativeGraphIteratorRowStart dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph answer events middle result fields failed inspected reads costs)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) (reference : graph.refs true source = some object)
    (present : registry.records object = some (table, state)) :
    ∃ after releaseEvents, NativeGraphIteratorReleasedRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state
      registry graph answer events after result fields failed inspected reads costs releaseEvents := by
  cases row with
  | error graph creation => exact ⟨registry, [], .allocationError registry graph creation⟩
  | created creation run =>
    have row := NativeGraphIteratorRowStart.created creation run
    have post := nativeGraphIteratorRowStart_payload_post dummy dummyPositive objectValue scratch hash source identity malloc iteratorMalloc object table state _ _ row ready reference present
    exact ⟨_, _, .released row (nativeSetIteratorClientRelease_exists _ _ _ post.2.1 post.1.words)⟩

theorem nativeGraphIteratorReleasedRowRun_post (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {fields : Option NativeSetIteratorFields} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    {releaseEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorReleasedRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph answer events after result fields failed inspected reads costs releaseEvents)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) (reference : graph.refs true source = some object)
    (present : registry.records object = some (table, state)) :
    NativeGraphSetBinding after result ∧ NativeSetRegistrySeparated scratch after ∧
      (failed = false → NativeGraphClientReady dummy objectValue scratch hash after result) ∧
      (∀ iterator, answer = some iterator → ¬ NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator)) ∧
      releaseEvents.length = (if answer.isSome then 1 else 0) := by
  cases run with
  | allocationError => exact ⟨ready.binding, ready.receivers.separated, (by intro impossible; cases impossible), (by intro iterator impossible; cases impossible), rfl⟩
  | released row release =>
    have payload := nativeGraphIteratorRowStart_payload_post dummy dummyPositive objectValue scratch hash source identity malloc iteratorMalloc object table state _ _ row ready reference present
    have normal := fun ok => nativeSetIteratorClientRelease_ready dummy objectValue scratch hash _ result (payload.1.normal ok).1 _ _ release
      payload.1.protectedIterator (payload.1.protectedIterator object table state payload.1.present).2.2.symm
    have invalid := nativeSetIteratorClientRelease_invalid _ _ _ release payload.2.2.1
    cases release
    exact ⟨payload.1.binding, payload.1.separated, normal, (by intro iterator same; cases same; exact invalid.1), rfl⟩

end LNF.Reducible
