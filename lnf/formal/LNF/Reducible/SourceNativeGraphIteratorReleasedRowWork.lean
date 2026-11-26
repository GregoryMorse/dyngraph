module

public import LNF.Reducible.SourceNativeGraphIteratorReleasedRow

public section

/-! The SAME released row keeps source refs/membership/event prefix and derives
primitive bounds. Client retirement changes no graph descriptor or source call;
full GC/refcount/library realization remains separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGraphIteratorReleasedRowRun_project (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {fields : Option NativeSetIteratorFields} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    {releaseEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorReleasedRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph answer events after result fields failed inspected reads costs releaseEvents) :
    ∃ middle, NativeGraphIteratorRowStart dummy objectValue scratch hash source identity malloc iteratorMalloc object table state
      registry graph answer events middle result fields failed inspected reads costs := by
  cases run with
  | allocationError graph creation => exact ⟨registry, .error registry graph creation⟩
  | released row release => exact ⟨_, row⟩

theorem nativeGraphIteratorReleasedRowRun_refs (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {fields : Option NativeSetIteratorFields} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    {releaseEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorReleasedRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph answer events after result fields failed inspected reads costs releaseEvents) :
    result.refs = graph.refs := by
  obtain ⟨middle, row⟩ := nativeGraphIteratorReleasedRowRun_project dummy objectValue scratch hash source identity malloc iteratorMalloc object table state run
  exact nativeGraphIteratorRowStart_refs dummy objectValue scratch hash source identity malloc iteratorMalloc object table state row

theorem nativeGraphIteratorReleasedRowRun_outgoing (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {fields : Option NativeSetIteratorFields} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    {releaseEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorReleasedRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph answer events after result fields failed inspected reads costs releaseEvents)
    (valid : SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph) (node : V) :
    sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord graph true node := by
  obtain ⟨middle, row⟩ := nativeGraphIteratorReleasedRowRun_project dummy objectValue scratch hash source identity malloc iteratorMalloc object table state run
  exact nativeGraphIteratorRowStart_outgoing dummy objectValue scratch hash source identity malloc iteratorMalloc object table state row valid node

theorem nativeGraphIteratorReleasedRowRun_source (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {fields : Option NativeSetIteratorFields} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    {releaseEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorReleasedRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph answer events after result fields failed inspected reads costs releaseEvents) :
    ∃ methodFailed, (methodFailed = true → failed = true) ∧ SourceGraphSetRun 16 hash nativeSetHashWord64 objectValue events graph result methodFailed := by
  obtain ⟨middle, row⟩ := nativeGraphIteratorReleasedRowRun_project dummy objectValue scratch hash source identity malloc iteratorMalloc object table state run
  exact nativeGraphIteratorRowStart_project dummy objectValue scratch hash source identity malloc iteratorMalloc object table state row

theorem nativeGraphIteratorReleasedRowRun_membership (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {fields : Option NativeSetIteratorFields} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    {releaseEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorReleasedRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph answer events after result fields failed inspected reads costs releaseEvents)
    (ok : failed = false) (valid : SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph)
    (actual : sourceGraphOutgoingTables graph source = state.array.entries.map sourceSetProbeSlot) (node key : V) :
    key ∈ sourceGraphSetKeys result false node ↔ key ∈ sourceGraphSetKeys graph false node ∨
      (key, node) ∈ (sourceGraphSetKeys graph true source).map (fun target => (source, target)) := by
  obtain ⟨middle, row⟩ := nativeGraphIteratorReleasedRowRun_project dummy objectValue scratch hash source identity malloc iteratorMalloc object table state run
  exact nativeGraphIteratorRowStart_membership dummy objectValue scratch hash source identity malloc iteratorMalloc object table state row ok valid actual node key

theorem nativeGraphIteratorReleasedRowRun_counts (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {fields : Option NativeSetIteratorFields} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    {releaseEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorReleasedRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph answer events after result fields failed inspected reads costs releaseEvents) :
    events.length = costs.length ∧ reads.length ≤ (pythonSetKeys (state.array.entries.map sourceSetProbeSlot)).length + 1 ∧
      inspected ≤ state.array.entries.length ∧ (reads.map List.length).sum ≤ 2 * inspected + 10 * reads.length ∧ releaseEvents.length ≤ 1 := by
  obtain ⟨middle, row⟩ := nativeGraphIteratorReleasedRowRun_project dummy objectValue scratch hash source identity malloc iteratorMalloc object table state run
  have counts := nativeGraphIteratorRowStart_counts dummy objectValue scratch hash source identity malloc iteratorMalloc object table state row
  refine ⟨counts.1, counts.2.1, counts.2.2.1, counts.2.2.2, ?_⟩
  cases run with
  | allocationError => simp
  | released row release => rw [(nativeSetIteratorClientRelease_project _ _ _ release).2.2.2]; exact Nat.le_refl 1

end LNF.Reducible
