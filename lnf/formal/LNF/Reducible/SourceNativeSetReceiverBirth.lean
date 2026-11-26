module

public import LNF.Reducible.SourceNativeSetReceiverHistory

public section

/-! Native empty receiver reset supplies the actual start of finite client
histories. Normal prefix counters match the computed metadata walk and its
historical peak bounds current retained capacity, including allocation errors.
Object allocation/refcount/type/GC construction is not inferred from reset. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def nativeSetReceiverBirth (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object : Nat) : NativeSetReceiverState V :=
  ⟨allocations, nativeSetResetMin8 heap object, object + 64, sourceSetStoredBirth⟩

omit [DecidableEq V] in
theorem nativeSetReceiverBirth_ready (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat)
    (objectOwned : NativeWordOwns allocations (nativeSetObjectBuffer object)) (scratchOwned : NativeWordOwns allocations (nativeSetTableBuffer scratch 8))
    (separate : NativeWordBuffersDisjoint (nativeSetObjectBuffer object) (nativeSetTableBuffer scratch 8)) :
    NativeSetReceiverReady dummy objectValue object scratch (nativeSetReceiverBirth allocations heap object) := by
  have birthValid := sourceSetArrayValid_birth 16 (fun (_ : V) => (0 : Int)) nativeSetHashWord64 objectValue
  refine ⟨allocationsValid, nativeSetResetMin8_heap_valid allocations allocationsValid heap heapValid object objectOwned,
    nativeSetResetMin8_stored_birth heap dummy objectValue object (nativeWordOwns_valid allocations allocationsValid _ objectOwned),
    nativeSetStorage_small allocations object objectOwned, sourceSetStoredMatches_birth, birthValid.1, birthValid.2.1, ?_⟩
  exact ⟨(fun external => False.elim (external rfl)), scratchOwned, separate,
    nativeWordSubview_disjoint _ _ _ _ (nativeSetSmall_subview object) (nativeWordSubview_refl _) separate⟩

theorem nativeSetReceiverRun_birth_capacity (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) (hash : V → Int)
    (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (ready : NativeSetReceiverReady dummy objectValue object scratch (nativeSetReceiverBirth allocations heap object))
    {requests : List (NativeSetReceiverRequest V)} {branches : List PythonSetMutationBranch} {outcome : NativeSetReceiverOutcome V} {costs : List SourceSetCallCost}
    (run : NativeSetReceiverRun dummy objectValue object scratch hash requests (nativeSetReceiverBirth allocations heap object) branches outcome costs) :
    (nativeSetReceiverReturned outcome).state.array.entries.length ≤ 8 + 8 * (pythonSetMetadataHistory branches).peakUsed := by
  have prefixReady := nativeSetReceiverRun_prefix_ready dummy objectValue object scratch hash run ready
  have metadata : (nativeSetReceiverPrefix outcome).state.metadata = (pythonSetMetadataHistory branches).finalState :=
    nativeSetReceiverRun_prefix_metadata dummy objectValue object scratch hash run ready
  have capacity : (nativeSetReceiverPrefix outcome).state.array.entries.length = (pythonSetMetadataHistory branches).finalState.capacity :=
    (congrArg PythonSetMetadata.capacity prefixReady.countMatch).symm.trans (congrArg PythonSetMetadata.capacity metadata)
  rw [nativeSetReceiverRun_returned_capacity dummy objectValue object scratch hash run ready, capacity]
  exact pythonSetMetadataHistory_capacity branches

theorem nativeSetReceiverRun_birth_invariant (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) (hash : V → Int)
    (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (ready : NativeSetReceiverReady dummy objectValue object scratch (nativeSetReceiverBirth allocations heap object))
    {requests : List (NativeSetReceiverRequest V)} {branches : List PythonSetMutationBranch} {outcome : NativeSetReceiverOutcome V} {costs : List SourceSetCallCost}
    (run : NativeSetReceiverRun dummy objectValue object scratch hash requests (nativeSetReceiverBirth allocations heap object) branches outcome costs)
    (entries : ∀ request, request ∈ requests → NativeSetEntryValid dummy objectValue (.active request.query request.identity (hash request.query))) :
    SourceSetArrayValid 16 hash nativeSetHashWord64 objectValue (nativeSetReceiverPrefix outcome).state.array :=
  nativeSetReceiverRun_prefix_invariant dummy objectValue object scratch hash run entries ready (sourceSetArrayValid_birth 16 hash nativeSetHashWord64 objectValue)

theorem nativeSetReceiverBirth_history_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (object scratch : Nat)
    (objectOwned : NativeWordOwns allocations (nativeSetObjectBuffer object)) (scratchOwned : NativeWordOwns allocations (nativeSetTableBuffer scratch 8))
    (separate : NativeWordBuffersDisjoint (nativeSetObjectBuffer object) (nativeSetTableBuffer scratch 8)) (hash : V → Int)
    (requests : List (NativeSetReceiverRequest V)) (valid : ∀ request, request ∈ requests → NativeSetReceiverRequestValid dummy objectValue hash request) :
    ∃ branches outcome costs,
      NativeOwnedWordRun allocations (nativeSetResetMin8_events object) heap (nativeSetReceiverBirth (V := V) allocations heap object).heap ∧
      NativeSetReceiverRun dummy objectValue object scratch hash requests (nativeSetReceiverBirth allocations heap object) branches outcome costs ∧
      (nativeSetReceiverPrefix outcome).state.metadata = (pythonSetMetadataHistory branches).finalState ∧
      (nativeSetReceiverReturned outcome).state.array.entries.length ≤ 8 + 8 * (pythonSetMetadataHistory branches).peakUsed ∧
      NativeWordAllocationsValid (nativeSetReceiverReturned outcome).allocations ∧ NativeWordHeapValid (nativeSetReceiverReturned outcome).heap ∧
      NativeSetStoredWords (nativeSetReceiverReturned outcome).heap dummy objectValue object (nativeSetReceiverReturned outcome).table (nativeSetReceiverReturned outcome).state ∧
      NativeSetStorage (nativeSetReceiverReturned outcome).allocations object (nativeSetReceiverReturned outcome).table (nativeSetReceiverReturned outcome).state.array.entries.length ∧
      SourceSetStoredMatches (nativeSetReceiverReturned outcome).state ∧
      NativeSetCallReady (nativeSetReceiverReturned outcome).allocations object (nativeSetReceiverReturned outcome).table (nativeSetReceiverReturned outcome).state.array.entries.length scratch ∧
      costs.length = branches.length + (if nativeSetReceiverFailed outcome then 1 else 0) ∧ costs.length ≤ requests.length ∧
      SourceSetArrayValid 16 hash nativeSetHashWord64 objectValue (nativeSetReceiverPrefix outcome).state.array := by
  have ready := nativeSetReceiverBirth_ready allocations allocationsValid heap heapValid dummy objectValue object scratch objectOwned scratchOwned separate
  obtain ⟨branches, outcome, costs, run⟩ := nativeSetReceiverRun_exists dummy dummyPositive dummyBound objectValue object scratch hash requests valid _ ready
  have fields := nativeSetReceiverRun_returned_fields dummy objectValue object scratch hash run ready
  exact ⟨branches, outcome, costs, nativeSetResetMin8_owned allocations heap object objectOwned, run,
    nativeSetReceiverRun_prefix_metadata dummy objectValue object scratch hash run ready,
    nativeSetReceiverRun_birth_capacity dummy objectValue object scratch hash allocations heap ready run,
    fields.1, fields.2.1, fields.2.2.1, fields.2.2.2.1, fields.2.2.2.2.1, fields.2.2.2.2.2,
    nativeSetReceiverRun_call_count dummy objectValue object scratch hash run,
    nativeSetReceiverRun_calls_bounded dummy objectValue object scratch hash run,
    nativeSetReceiverRun_birth_invariant dummy objectValue object scratch hash allocations heap ready run (fun request present => (valid request present).entry)⟩

end LNF.Reducible
