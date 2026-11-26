module

public import LNF.Reducible.SourceNativeGCIteratorInitial
import LNF.Reducible.SourceNativeGraphGCIteratorReferenceFrame

public section

/-! SAME actual byte GC creation starts the existing current WORD field/
pred-add row at its derived aligned projection, with a borrowed iterator and
whole eight-word owner. NULL/TRUE are pending handoffs and start no row.
The word body still requires bulk byte/library/callback realization; this
composition does not certify complete byte row execution or teardown. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeGraphGCIteratorRowRun (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat)
    (gcMalloc : NativeSetRegistry V → Nat → Option Nat) (addresses : NativeGCControlAddresses) (values : NativeGCControlValues)
    (object table : Nat) (state : SourceSetStoredState V) (count type tstate interpGCOffset : Nat) :
    NativeSetRegistry V → NativeByteHeap → SourceGraphSetState V → NativeGCIteratorTrackOutcome → List (SourceGraphSetEvent V) →
      NativeSetRegistry V → SourceGraphSetState V → Option NativeSetIteratorFields → Option Bool → Nat →
        List (List NativeOwnedMemoryEvent) → List SourceSetCallCost → List NativeByteMemoryEvent → Prop where
  | error {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {graph : SourceGraphSetState V} {creationEvents : List NativeByteMemoryEvent} :
      NativeGCIteratorByteTrackRun gcMalloc addresses values object state.metadata.used count type tstate interpGCOffset registry heap .allocationError after afterHeap creationEvents →
      NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
        registry heap graph .allocationError [] after graph none none 0 [] [] creationEvents
  | collector {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {graph : SourceGraphSetState V} {iterator : Nat} {creationEvents : List NativeByteMemoryEvent} :
      NativeGCIteratorByteTrackRun gcMalloc addresses values object state.metadata.used count type tstate interpGCOffset registry heap (.collectorHandoff iterator) after afterHeap creationEvents →
      NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
        registry heap graph (.collectorHandoff iterator) [] after graph none none 0 [] [] creationEvents
  | completed {registry created after : NativeSetRegistry V} {heap createdHeap : NativeByteHeap} {graph result : SourceGraphSetState V} {iterator : Nat}
      {fields : NativeSetIteratorFields} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots : Nat}
      {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {creationEvents : List NativeByteMemoryEvent} :
      NativeGCIteratorByteTrackRun gcMalloc addresses values object state.metadata.used count type tstate interpGCOffset registry heap (.tracked iterator) created createdHeap creationEvents →
      NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state state.array.entries
        (nativeSetIteratorInitialFields object state.metadata.used) created graph events after result fields failed slots reads costs →
      NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
        registry heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents

variable {dummy : Nat} {objectValue : Nat → V} {scratch : Nat} {hash : V → Int}
variable {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {object table count type tstate interpGCOffset : Nat}
variable {state : SourceSetStoredState V} {source : V} {identity : Nat}
variable {malloc : V → NativeSetReceiverState V → Nat → Option Nat} {gcMalloc : NativeSetRegistry V → Nat → Option Nat}
variable {addresses : NativeGCControlAddresses} {values : NativeGCControlValues}
variable {outcome : NativeGCIteratorTrackOutcome} {events : List (SourceGraphSetEvent V)} {fields : Option NativeSetIteratorFields} {failure : Option Bool} {slots : Nat}
variable {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {creationEvents : List NativeByteMemoryEvent}

theorem nativeGraphGCIteratorRowRun_exists
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (reference : graph.refs true source = some object)
    (valid : ∀ target, target ∈ pythonSetKeys (state.array.entries.map sourceSetProbeSlot) → NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity, malloc target⟩)
    (registered : ∀ target, target ∈ pythonSetKeys (state.array.entries.map sourceSetProbeSlot) → ∃ receiver, graph.refs false target = some receiver) :
    ∃ outcome events after result fields failure slots reads costs creationEvents,
      NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
        registry initial.heap graph outcome events after result fields failure slots reads costs creationEvents := by
  obtain ⟨outcome, created, createdHeap, creationEvents, creation⟩ := nativeGCIteratorInitial_create initial
  cases outcome with
  | allocationError => exact ⟨_, [], created, graph, none, none, 0, [], [], creationEvents, .error creation⟩
  | collectorHandoff iterator => exact ⟨_, [], created, graph, none, none, 0, [], [], creationEvents, .collector creation⟩
  | tracked iterator =>
    have post := nativeGCIteratorInitial_tracked_post initial creation
    obtain ⟨gcBase, sameIterator, live, owned, protectedGC, tracked, headPositive⟩ := post.2.2.2.2
    have protectedIterator : NativeSetIteratorProtected scratch created iterator := by rw [sameIterator]; exact nativeGCIteratorProtected_client scratch created gcBase protectedGC
    have records := (nativeGCIteratorInitial_prefix initial creation).2.1
    have present : created.records object = some (table, state) := by rw [records]; exact initial.present
    have cursor := nativeSetIteratorInitialWords_cursor dummy objectValue scratch created.allocations created.heap iterator object table state
      (post.1.receivers.fields object table state present) post.2.1
    obtain ⟨events, after, result, fields, failed, slots, reads, costs, row⟩ := nativeGraphIteratorRowRun_exists dummy dummyPositive dummyBound objectValue scratch hash source identity malloc
      iterator object table state state.array.entries (nativeSetIteratorInitialFields object state.metadata.used) created graph post.1 reference present owned protectedIterator cursor valid registered
    exact ⟨_, events, after, result, some fields, some failed, slots, reads, costs, creationEvents, .completed creation row⟩

theorem nativeGraphGCIteratorRowRun_post
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (run : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph outcome events after result fields failure slots reads costs creationEvents) :
    NativeGraphSetBinding after result ∧ NativeSetRegistrySeparated scratch after ∧
      (failure = some false → NativeGraphClientReady dummy objectValue scratch hash after result) ∧
      (∀ iterator, outcome = .tracked iterator → ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ nativeGCAllocationBuffer gcBase 6 ∈ after.allocations ∧
        NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator) ∧ NativeGCIteratorProtected scratch after gcBase ∧
        NativeObjectHeaderWords after.heap iterator 1 type ∧ after.heap object = some (count + 1) ∧ after.heap gcBase = some initial.head ∧ 0 < initial.head) := by
  cases run with
  | error creation | collector creation =>
    have ready := nativeGCIteratorInitial_ready initial creation
    exact ⟨ready.binding, ready.receivers.separated, (by intro impossible; cases impossible), (by intro iterator impossible; cases impossible)⟩
  | completed creation row =>
    rename_i created createdHeap iterator resultFields failed
    have post := nativeGCIteratorInitial_tracked_post initial creation
    obtain ⟨gcBase, sameIterator, live, owned, protectedGC, tracked, headPositive⟩ := post.2.2.2.2
    have protectedIterator : NativeSetIteratorProtected scratch created iterator := by rw [sameIterator]; exact nativeGCIteratorProtected_client scratch created gcBase protectedGC
    have records := (nativeGCIteratorInitial_prefix initial creation).2.1
    have present : created.records object = some (table, state) := by rw [records]; exact initial.present
    have cursor := nativeSetIteratorInitialWords_cursor dummy objectValue scratch created.allocations created.heap iterator object table state (post.1.receivers.fields object table state present) post.2.1
    have payload := nativeGraphIteratorRowRun_post dummy dummyPositive objectValue scratch hash source identity malloc _ object table state row
      post.1 reference present owned protectedIterator cursor
    have header := nativeGraphIteratorRowRun_header dummy objectValue scratch hash source identity malloc _ object table 1 type state row owned protectedIterator post.2.2.2.1
    have gcRow := row
    rw [sameIterator] at gcRow
    have kept := nativeGraphIteratorRowRun_gc_owner dummy objectValue scratch hash source identity malloc gcBase object table state gcRow live protectedGC
    have countFrame := nativeGraphIteratorGCRowRun_outgoing_words dummy objectValue scratch hash source identity malloc gcBase object table state gcRow
      post.1 reference present live protectedGC object (nativeWordAddress_member _ 0 (by change 0 < 25; decide))
    have prefixFrame := nativeGraphIteratorGCRowRun_prefix_frame dummy objectValue scratch hash source identity malloc gcBase object table state gcRow
      live protectedGC gcBase (nativeWordAddress_member _ 0 (by change 0 < 2; decide))
    refine ⟨payload.binding, payload.separated, ?_, ?_⟩
    · intro ok; have same := Option.some.inj ok; exact (payload.normal same).1
    · intro iterator same
      cases same
      exact ⟨gcBase, sameIterator, kept.1, payload.owned, kept.2, header, countFrame.trans post.2.2.1, prefixFrame.trans tracked, headPositive⟩

theorem nativeGraphGCIteratorRowRun_project {initialHeap : NativeByteHeap}
    (run : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initialHeap graph outcome events after result fields failure slots reads costs creationEvents) :
    ∃ methodFailed, (methodFailed = true → failure = some true) ∧ SourceGraphSetRun 16 hash nativeSetHashWord64 objectValue events graph result methodFailed := by
  cases run with
  | error | collector => exact ⟨false, (by intro impossible; cases impossible), .done _⟩
  | completed creation row => exact ⟨_, fun failed => congrArg some failed, nativeGraphIteratorRowRun_project dummy objectValue scratch hash source identity malloc _ object table state row⟩

end LNF.Reducible
