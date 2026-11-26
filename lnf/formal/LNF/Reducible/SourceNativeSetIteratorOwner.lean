module

public import LNF.Reducible.SourceNativeGraphIteratorConstructorWork

public section

/-! The SAME selected call paths retain the actual whole iterator owner,
not only a borrowed view. Current row calls derive protected ranges and memory
validity on every result, including the partial failed add. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeSetRegistryCall_iterator_owner (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (object : Nat) (request : NativeSetReceiverRequest V)
    {outcome : Option PythonSetMutationBranch} {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost}
    (call : NativeSetRegistryCall dummy objectValue scratch hash object request registry outcome result cost)
    (iterator : Nat) (live : nativeSetIteratorBuffer iterator ∈ registry.allocations)
    (protectedIterator : NativeSetIteratorProtected scratch registry iterator) :
    nativeSetIteratorBuffer iterator ∈ result.allocations ∧ NativeSetIteratorProtected scratch (nativeSetRegistryWrite registry object result) iterator := by
  have owned : NativeWordOwns registry.allocations (nativeSetIteratorBuffer iterator) := ⟨_, live, nativeWordSubview_refl _⟩
  have protectedAfter := nativeSetRegistryCall_iterator_protected dummy objectValue scratch hash registry object request call iterator owned protectedIterator
  obtain ⟨table, state, present, receiverCall, geometry, frames⟩ := call
  obtain ⟨choice, answer, source, native, path, post, ranges, costs⟩ := receiverCall
  have retained := nativeSetStoredCallClientPath_keeps_owner registry.allocations registry.heap dummy object table state request.query request.identity (hash request.query)
    (request.malloc (nativeSetRegistryReceiver registry table state)) path _ live (by change 0 < 6; decide) (protectedIterator object table state present).2.1.symm
  exact ⟨retained, protectedAfter⟩

theorem nativeGraphCallStep_iterator_owner (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {request : NativeGraphCallRequest V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {event : SourceGraphSetEvent V} {failed : Bool} {cost : SourceSetCallCost}
    (step : NativeGraphCallStep dummy objectValue scratch hash request registry graph after result event failed cost)
    (iterator : Nat) (live : nativeSetIteratorBuffer iterator ∈ registry.allocations)
    (protectedIterator : NativeSetIteratorProtected scratch registry iterator) :
    nativeSetIteratorBuffer iterator ∈ after.allocations ∧ NativeSetIteratorProtected scratch after iterator := by
  cases step with
  | call object table record before branch nativeResult cost reference found completed present call source =>
    exact nativeSetRegistryCall_iterator_owner dummy objectValue scratch hash registry object request.request call iterator live protectedIterator

theorem nativeGraphCallStep_memory_valid (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {request : NativeGraphCallRequest V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {event : SourceGraphSetEvent V} {failed : Bool} {cost : SourceSetCallCost}
    (step : NativeGraphCallStep dummy objectValue scratch hash request registry graph after result event failed cost) :
    NativeWordAllocationsValid after.allocations ∧ NativeWordHeapValid after.heap := by
  cases step with
  | call object table record before branch nativeResult cost reference found completed present call source =>
    obtain ⟨oldTable, state, current, receiverCall, geometry, frames⟩ := call
    obtain ⟨choice, answer, kernel, native, path, post, ranges, costs⟩ := receiverCall
    exact ⟨post.1, post.2.1⟩

theorem nativeGraphIteratorRowRun_owner (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    nativeSetIteratorBuffer iterator ∈ registry.allocations → NativeSetIteratorProtected scratch registry iterator →
      nativeSetIteratorBuffer iterator ∈ after.allocations ∧ NativeSetIteratorProtected scratch after iterator := by
  induction run with
  | done => intro live protectedIterator; exact ⟨live, protectedIterator⟩
  | error found scan step => intro live protectedIterator; exact nativeGraphCallStep_iterator_owner dummy objectValue scratch hash step iterator live protectedIterator
  | next found scan step tail ih =>
    intro live protectedIterator
    have retained := nativeGraphCallStep_iterator_owner dummy objectValue scratch hash step iterator live protectedIterator
    exact ih retained.1 retained.2

theorem nativeGraphIteratorRowRun_memory_valid (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    NativeWordAllocationsValid registry.allocations → NativeWordHeapValid registry.heap → NativeWordAllocationsValid after.allocations ∧ NativeWordHeapValid after.heap := by
  induction run with
  | done entries fields registry graph afterHeap resultFields reads found scan =>
    intro allocationsValid heapValid
    exact ⟨allocationsValid, nativeOwnedMemoryRun_heap_valid registry.allocations allocationsValid
      (nativeSetIteratorNextRun_memory registry.allocations registry.heap iterator fields dummy objectValue table state scan) heapValid⟩
  | error found scan step => intro allocationsValid heapValid; exact nativeGraphCallStep_memory_valid dummy objectValue scratch hash step
  | next found scan step tail ih =>
    intro allocationsValid heapValid
    have current := nativeGraphCallStep_memory_valid dummy objectValue scratch hash step
    exact ih current.1 current.2

end LNF.Reducible
