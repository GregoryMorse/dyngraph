module

public import LNF.Reducible.SourceNativeGraphIteratorRowPost
import LNF.Reducible.SourceNativeGraphNextNested

public section

/-! Row creation failure and set-method failure have distinct source traces.
Created field rows derive current readiness and actual source outgoing frames;
all outcomes retain binding/separation and the same executed event/cost prefix. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGraphIteratorRowRun_refs (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    result.refs = graph.refs := by
  induction run with
  | done => rfl
  | error found scan step => exact nativeGraphCallStep_refs dummy objectValue scratch hash step
  | next found scan step tail ih =>
    exact ih.trans (nativeGraphCallStep_refs dummy objectValue scratch hash step)

theorem nativeGraphIteratorRowRun_outgoing (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph →
      ∀ node, sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord graph true node := by
  induction run with
  | done => intro valid node; rfl
  | @error entries fields nextFields target registry after graph result afterHeap event reads cost found scan step =>
    intro valid node
    exact nativeGraphPredCallStep_outgoing dummy objectValue scratch hash source target identity (malloc target) step valid node
  | @next entries fields nextFields resultFields target registry middle after graph nextGraph result afterHeap event events failed reads more inspected cost costs found scan step tail ih =>
    intro valid node
    have nextValid := sourceGraphSetStep_valid 16 (by omega) hash nativeSetHashWord64 objectValue (nativeGraphCallStep_source dummy objectValue scratch hash step) valid
    exact (ih nextValid node).trans (nativeGraphPredCallStep_outgoing dummy objectValue scratch hash source target identity (malloc target) step valid node)

theorem nativeGraphIteratorRowStart_post (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {fields : Option NativeSetIteratorFields} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowStart dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph answer events after result fields failed inspected reads costs)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) (reference : graph.refs true source = some object)
    (present : registry.records object = some (table, state)) :
    NativeGraphSetBinding after result ∧ NativeSetRegistrySeparated scratch after ∧
      (failed = false → NativeGraphClientReady dummy objectValue scratch hash after result) := by
  cases run with
  | error => exact ⟨ready.binding, ready.receivers.separated, by intro impossible; cases impossible⟩
  | created creation row =>
    rename_i iterator resultFields
    cases creation with
    | created registry response fresh =>
      have bornReady := nativeSetIteratorBornRegistry_ready dummy objectValue scratch hash registry graph ready iterator object state.metadata.used fresh
      have cursor := nativeSetIteratorCursor_born dummy objectValue scratch hash registry graph ready object table state present iterator fresh
      have protectedIterator := nativeSetIteratorBornRegistry_protected dummy objectValue scratch hash registry graph ready iterator object state.metadata.used fresh
      have post := nativeGraphIteratorRowRun_post dummy dummyPositive objectValue scratch hash source identity malloc iterator object table state row
        bornReady reference present (nativeWordOwns_fresh registry.allocations _) protectedIterator cursor
      exact ⟨post.binding, post.separated, fun ok => (post.normal ok).1⟩

theorem nativeGraphIteratorRowStart_project (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {fields : Option NativeSetIteratorFields} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowStart dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph answer events after result fields failed inspected reads costs) :
    ∃ methodFailed, (methodFailed = true → failed = true) ∧ SourceGraphSetRun 16 hash nativeSetHashWord64 objectValue events graph result methodFailed := by
  cases run with
  | error => exact ⟨false, (by intro impossible; cases impossible), .done _⟩
  | created creation row => exact ⟨_, id, nativeGraphIteratorRowRun_project dummy objectValue scratch hash source identity malloc _ object table state row⟩

theorem nativeGraphIteratorRowStart_refs (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {fields : Option NativeSetIteratorFields} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowStart dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph answer events after result fields failed inspected reads costs) :
    result.refs = graph.refs := by
  cases run with
  | error => rfl
  | created creation row => exact nativeGraphIteratorRowRun_refs dummy objectValue scratch hash source identity malloc _ object table state row

theorem nativeGraphIteratorRowStart_outgoing (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {fields : Option NativeSetIteratorFields} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowStart dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph answer events after result fields failed inspected reads costs)
    (valid : SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph) (node : V) :
    sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord graph true node := by
  cases run with
  | error => rfl
  | created creation row => exact nativeGraphIteratorRowRun_outgoing dummy objectValue scratch hash source identity malloc _ object table state row valid node

theorem nativeGraphIteratorRowStart_counts (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {fields : Option NativeSetIteratorFields} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowStart dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph answer events after result fields failed inspected reads costs) :
    events.length = costs.length ∧ reads.length ≤ (pythonSetKeys (state.array.entries.map sourceSetProbeSlot)).length + 1 ∧
      inspected ≤ state.array.entries.length ∧ (reads.map List.length).sum ≤ 2 * inspected + 10 * reads.length := by
  cases run with
  | error => simp
  | created creation row => exact ⟨(nativeGraphIteratorRowRun_counts dummy objectValue scratch hash source identity malloc _ object table state row).1,
      nativeGraphIteratorRowRun_calls_bound dummy objectValue scratch hash source identity malloc _ object table state row,
      nativeGraphIteratorRowRun_inspected dummy objectValue scratch hash source identity malloc _ object table state row,
      nativeGraphIteratorRowRun_event_bound dummy objectValue scratch hash source identity malloc _ object table state row⟩

end LNF.Reducible
