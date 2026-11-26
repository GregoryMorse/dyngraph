module

public import LNF.Reducible.SourceNativeGraphGCIteratorRow
import LNF.Reducible.SourceNativeGraphGCIteratorReferenceFrame

public section

/-! SAME GC-created word rows derive source projection, finite physical
capacity/read/API charges and current attached versus NULL pointer. These
expression counts do not certify bulk byte/library or machine timing. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]
variable {dummy : Nat} {objectValue : Nat → V} {scratch : Nat} {hash : V → Int}
variable {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {object table count type tstate interpGCOffset : Nat}
variable {state : SourceSetStoredState V} {source : V} {identity : Nat}
variable {malloc : V → NativeSetReceiverState V → Nat → Option Nat} {gcMalloc : NativeSetRegistry V → Nat → Option Nat}
variable {addresses : NativeGCControlAddresses} {values : NativeGCControlValues} {initialHeap : NativeByteHeap}
variable {outcome : NativeGCIteratorTrackOutcome} {events : List (SourceGraphSetEvent V)} {fields : Option NativeSetIteratorFields} {failure : Option Bool} {slots : Nat}
variable {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {creationEvents : List NativeByteMemoryEvent}

theorem nativeGraphGCIteratorRowRun_counts
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (run : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph outcome events after result fields failure slots reads costs creationEvents) :
    creationEvents.length ≤ 29 ∧ events.length = costs.length ∧ slots ≤ state.array.entries.length ∧
      reads.length ≤ (pythonSetKeys (state.array.entries.map sourceSetProbeSlot)).length + 1 ∧
      (reads.map List.length).sum ≤ 2 * slots + 10 * reads.length := by
  cases run with
  | error creation | collector creation => exact ⟨(nativeGCIteratorInitial_prefix initial creation).2.2, rfl, Nat.zero_le _, by simp, by simp⟩
  | completed creation row =>
    exact ⟨(nativeGCIteratorInitial_prefix initial creation).2.2,
      (nativeGraphIteratorRowRun_counts dummy objectValue scratch hash source identity malloc _ object table state row).1,
      nativeGraphIteratorRowRun_inspected dummy objectValue scratch hash source identity malloc _ object table state row,
      nativeGraphIteratorRowRun_calls_bound dummy objectValue scratch hash source identity malloc _ object table state row,
      nativeGraphIteratorRowRun_event_bound dummy objectValue scratch hash source identity malloc _ object table state row⟩

theorem nativeGraphGCIteratorRowRun_refs
    (run : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initialHeap graph outcome events after result fields failure slots reads costs creationEvents) : result.refs = graph.refs := by
  cases run with
  | error | collector => rfl
  | completed creation row => exact nativeGraphIteratorRowRun_refs dummy objectValue scratch hash source identity malloc _ object table state row

theorem nativeGraphGCIteratorRowRun_outgoing
    (run : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initialHeap graph outcome events after result fields failure slots reads costs creationEvents)
    (valid : SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph) (node : V) :
    sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord graph true node := by
  cases run with
  | error | collector => rfl
  | completed creation row => exact nativeGraphIteratorRowRun_outgoing dummy objectValue scratch hash source identity malloc _ object table state row valid node

theorem nativeGraphGCIteratorRowRun_membership
    (run : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initialHeap graph outcome events after result fields failure slots reads costs creationEvents)
    (ok : failure = some false) (valid : SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph) (node key : V) :
    key ∈ sourceGraphSetKeys result false node ↔ key ∈ sourceGraphSetKeys graph false node ∨
      (key, node) ∈ (pythonSetKeys (state.array.entries.map sourceSetProbeSlot)).map (fun target => (source, target)) := by
  cases run with
  | error | collector => cases ok
  | completed creation row => exact nativeGraphIteratorRowRun_membership dummy objectValue scratch hash source identity malloc _ object table state row (Option.some.inj ok) valid node key

theorem nativeGraphGCIteratorRowRun_completed_post
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    {iterator : Nat} {fields : NativeSetIteratorFields} {failed : Bool}
    (run : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents) :
    NativeGraphIteratorRowPost dummy objectValue scratch hash iterator object table state after result fields failed ∧
      fields.setPointer = (if failed then object else 0) ∧ NativeSetReceiverReady dummy objectValue object scratch (nativeSetRegistryReceiver after table state) := by
  cases run with
  | completed creation row =>
    rename_i created createdHeap
    have post := nativeGCIteratorInitial_tracked_post initial creation
    obtain ⟨gcBase, sameIterator, live, owned, protectedGC, tracked, headPositive⟩ := post.2.2.2.2
    have protectedIterator : NativeSetIteratorProtected scratch created iterator := by rw [sameIterator]; exact nativeGCIteratorProtected_client scratch created gcBase protectedGC
    have records := (nativeGCIteratorInitial_prefix initial creation).2.1
    have present : created.records object = some (table, state) := by rw [records]; exact initial.present
    have cursor := nativeSetIteratorInitialWords_cursor dummy objectValue scratch created.allocations created.heap iterator object table state
      (post.1.receivers.fields object table state present) post.2.1
    have payload := nativeGraphIteratorRowRun_post dummy dummyPositive objectValue scratch hash source identity malloc iterator object table state row post.1 reference present owned protectedIterator cursor
    have gcRow := row
    rw [sameIterator] at gcRow
    have receiver := nativeGraphIteratorGCRowRun_outgoing_ready dummy objectValue scratch hash source identity malloc gcBase object table state gcRow post.1 reference present live protectedGC
    refine ⟨payload, ?_, receiver⟩
    cases failed with
    | false => exact (payload.normal rfl).2.1
    | true => exact nativeGraphIteratorRowRun_failed_pointer dummy dummyPositive objectValue scratch hash source identity malloc iterator object table state row rfl post.1 reference present owned protectedIterator cursor

end LNF.Reducible
