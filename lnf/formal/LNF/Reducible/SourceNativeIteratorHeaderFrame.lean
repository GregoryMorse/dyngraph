module

public import LNF.NativeObjectHeader
public import LNF.Reducible.SourceNativeGraphIteratorReferenceRowPost

public section

/-! Iterator header birth and lifetime on the SAME client heaps. Literal next
writes stay beyond the two header words; actual pred adds frame the live
iterator owner. No caller-owned header/count output is an input to a row. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

theorem nativeObjectHeaderBuffer_iterator_subview (iterator : Nat) :
    NativeWordSubview (nativeObjectHeaderBuffer iterator) (nativeSetIteratorBuffer iterator) :=
  ⟨0, rfl, by change 0 + 2 ≤ 6; decide⟩

theorem nativeSetIteratorInit_header (heap : NativeWordHeap) (iterator object used count type : Nat)
    (header : NativeObjectHeaderWords heap iterator count type) :
    NativeObjectHeaderWords (nativeSetIteratorInit heap iterator object used) iterator count type := by
  unfold nativeSetIteratorInit
  exact nativeObjectHeaderWords_store_client _ iterator count type _ _
    (nativeObjectHeaderWords_store_client _ iterator count type _ _
      (nativeObjectHeaderWords_store_client _ iterator count type _ _
        (nativeObjectHeaderWords_store_client heap iterator count type _ _ header (by omega)) (by omega)) (by omega)) (by omega)

theorem nativeSetIteratorGuardRun_header (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (current count type : Nat) {outcome : NativeSetIteratorGuardOutcome} {after : NativeWordHeap}
    {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorGuardRun allocations heap iterator fields current outcome after result events)
    (header : NativeObjectHeaderWords heap iterator count type) : NativeObjectHeaderWords after iterator count type := by
  cases run with
  | detached | proceed => exact header
  | changed => exact nativeObjectHeaderWords_store_client heap iterator count type _ _ header (by omega)

theorem nativeSetIteratorAdvanceRun_header (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy table slots count type : Nat) {pointer : Option Nat} {inspected : Nat} {after : NativeWordHeap}
    {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table slots pointer inspected after result events)
    (header : NativeObjectHeaderWords heap iterator count type) : NativeObjectHeaderWords after iterator count type := by
  cases run with
  | exhausted | yielded =>
    exact nativeObjectHeaderWords_store_client _ iterator count type _ _
      (nativeObjectHeaderWords_store_client heap iterator count type _ _ header (by omega)) (by omega)

theorem nativeSetIteratorNextRun_header (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy : Nat) (objectValue : Nat → V) (table count type : Nat) (state : SourceSetStoredState V)
    {key : Option V} {failed : Bool} {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state key failed after result events inspected)
    (header : NativeObjectHeaderWords heap iterator count type) : NativeObjectHeaderWords after iterator count type := by
  cases run with
  | detached guard | changed guard => exact nativeSetIteratorGuardRun_header allocations heap iterator fields _ count type guard header
  | normal guard loads advance => exact nativeSetIteratorAdvanceRun_header allocations heap iterator fields dummy table _ count type advance header

variable [DecidableEq V]

theorem nativeObjectHeaderInitRun_registry_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator type : Nat) {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeObjectHeaderInitRun registry.allocations registry.heap iterator type after events)
    (protectedIterator : NativeSetIteratorProtected scratch registry iterator) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAfterRegistry registry after) graph := by
  have memory := nativeObjectHeaderInitRun_memory registry.allocations registry.heap iterator type run
  have heapValid := nativeOwnedMemoryRun_heap_valid registry.allocations ready.allocations memory ready.heap
  refine ⟨ready.allocations, heapValid, ready.scratchOwned, ⟨?_, ready.receivers.separated⟩, ready.graphValid, ready.graphReady, ready.binding⟩
  intro object table state present
  have current := ready.receivers.fields object table state present
  have regions := protectedIterator object table state present
  have objectSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeObjectHeaderBuffer_iterator_subview iterator) (nativeWordSubview_refl _) regions.1.symm
  have tableSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeObjectHeaderBuffer_iterator_subview iterator) (nativeWordSubview_refl _) regions.2.1.symm
  exact ⟨ready.allocations, heapValid,
    nativeSetStoredWords_client_frame registry.heap after dummy objectValue object table state current.represented
      (nativeObjectHeaderInitRun_frame registry.allocations registry.heap iterator type run _ objectSeparate)
      (nativeObjectHeaderInitRun_frame registry.allocations registry.heap iterator type run _ tableSeparate),
    current.storage, current.countMatch, current.allocation, current.metadata, current.ranges⟩

theorem nativeGraphCallStep_iterator_header (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {request : NativeGraphCallRequest V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {event : SourceGraphSetEvent V} {failed : Bool} {cost : SourceSetCallCost}
    (step : NativeGraphCallStep dummy objectValue scratch hash request registry graph after result event failed cost)
    (iterator count type : Nat) (owned : NativeWordOwns registry.allocations (nativeSetIteratorBuffer iterator))
    (protectedIterator : NativeSetIteratorProtected scratch registry iterator) (header : NativeObjectHeaderWords registry.heap iterator count type) :
    NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator) ∧ NativeSetIteratorProtected scratch after iterator ∧
      NativeObjectHeaderWords after.heap iterator count type := by
  cases step with
  | call receiver receiverTable record before branch nativeResult cost receiverRef found completed receiverPresent call sourceStep =>
    obtain ⟨oldTable, oldState, present, nativeCall, geometry, frames⟩ := call
    have frame := frames _ owned (by change 0 < 6; decide) (protectedIterator receiver oldTable oldState present)
    have protectedAfter := nativeSetRegistryCall_iterator_protected dummy objectValue scratch hash registry receiver _
      ⟨oldTable, oldState, present, nativeCall, geometry, frames⟩ iterator owned protectedIterator
    exact ⟨frame.1, protectedAfter,
      ⟨(frame.2 iterator (nativeWordAddress_member _ 0 (by change 0 < 6; decide))).trans header.1,
        (frame.2 (iterator + 8) (nativeWordAddress_member _ 1 (by change 1 < 6; decide))).trans header.2⟩⟩

theorem nativeGraphIteratorRowRun_header (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table count type : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed slots reads costs) :
    NativeWordOwns registry.allocations (nativeSetIteratorBuffer iterator) → NativeSetIteratorProtected scratch registry iterator →
      NativeObjectHeaderWords registry.heap iterator count type → NativeObjectHeaderWords after.heap iterator count type := by
  induction run with
  | done entries fields registry graph afterHeap resultFields reads found scan =>
    intro owned protectedIterator header
    exact nativeSetIteratorNextRun_header registry.allocations registry.heap iterator fields dummy objectValue table count type state scan header
  | @error entries fields nextFields target registry after graph result afterHeap event reads cost found scan step =>
    intro owned protectedIterator header
    have nextHeader := nativeSetIteratorNextRun_header registry.allocations registry.heap iterator fields dummy objectValue table count type state scan header
    exact (nativeGraphCallStep_iterator_header dummy objectValue scratch hash step iterator count type owned protectedIterator nextHeader).2.2
  | @next entries fields nextFields resultFields target registry middle after graph nextGraph result afterHeap event events failed reads more inspected cost costs found scan step tail ih =>
    intro owned protectedIterator header
    have nextHeader := nativeSetIteratorNextRun_header registry.allocations registry.heap iterator fields dummy objectValue table count type state scan header
    have middleHeader := nativeGraphCallStep_iterator_header dummy objectValue scratch hash step iterator count type owned protectedIterator nextHeader
    exact ih middleHeader.1 middleHeader.2.1 middleHeader.2.2

end LNF.Reducible
