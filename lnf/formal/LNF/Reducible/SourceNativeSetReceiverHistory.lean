module

public import LNF.Reducible.SourceNativeSetCallReady

public section

/-! Finite native client receiver histories are constructed from ordinary
initial live ranges/fields/counts and state-dependent primitive allocator
responses. Each actual call carries SAME lookup/prefix/resize/result/costs;
the first allocation error stops before another request and keeps its write.
Refcount/GC/callback/allocator implementation and whole graph/runtime stay open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure NativeSetReceiverState (V : Type u) where
  allocations : List NativeWordBuffer
  heap : NativeWordHeap
  table : Nat
  state : SourceSetStoredState V

@[expose] def nativeSetReceiverResult (result : NativeSetResizeDriverResult V) : NativeSetReceiverState V :=
  ⟨result.allocations, result.heap, result.destination, result.state⟩

structure NativeSetReceiverReady (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) (receiver : NativeSetReceiverState V) : Prop where
  allocationsValid : NativeWordAllocationsValid receiver.allocations
  heapValid : NativeWordHeapValid receiver.heap
  represented : NativeSetStoredWords receiver.heap dummy objectValue object receiver.table receiver.state
  storage : NativeSetStorage receiver.allocations object receiver.table receiver.state.array.entries.length
  countMatch : SourceSetStoredMatches receiver.state
  allocation : SourceSetArrayAllocationValid 16 receiver.state.array
  metadata : PythonSetMetadataValid (sourceSetProbeMetadata receiver.state.array.entries)
  ranges : NativeSetCallReady receiver.allocations object receiver.table receiver.state.array.entries.length scratch

structure NativeSetReceiverRequest (V : Type u) where
  adding : Bool
  query : V
  identity : Nat
  malloc : NativeSetReceiverState V → Nat → Option Nat

structure NativeSetReceiverRequestValid (dummy : Nat) (objectValue : Nat → V) (hash : V → Int) (request : NativeSetReceiverRequest V) : Prop where
  entry : NativeSetEntryValid dummy objectValue (.active request.query request.identity (hash request.query))
  allocator : ∀ receiver, NativeWordAllocationsValid receiver.allocations → NativeSetMallocProvenance receiver.allocations (request.malloc receiver)

@[expose] def NativeSetReceiverCall (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) (hash : V → Int)
    (request : NativeSetReceiverRequest V) (receiver : NativeSetReceiverState V)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult V) (cost : SourceSetCallCost) : Prop :=
  ∃ choice answer,
    SourceSetStoredCallRun 16 hash nativeSetHashWord64 (request.malloc receiver) request.query request.identity request.adding receiver.state outcome result.state cost ∧
    PythonSetProbeRun (nativeSetProbeArray receiver.heap dummy objectValue receiver.table) 64 receiver.state.array.tableBits request.query request.identity (hash request.query)
      (pythonSetProbeInitial receiver.state.array.tableBits (nativeSetHashWord64 (hash request.query))) answer cost.lookupPositions cost.lookupRounds cost.equalityCalls ∧
    NativeSetStoredCallClientPath receiver.allocations receiver.heap dummy object receiver.table receiver.state request.query request.identity (hash request.query)
      (request.malloc receiver) request.adding answer choice result ∧
    NativeSetStoredCallClientPost dummy objectValue object result ∧
    NativeSetCallReady result.allocations object result.destination result.state.array.entries.length scratch ∧
    cost.resizeScans = result.scans ∧ cost.resizeSlots = result.slots ∧ cost.resizeRounds = result.rounds

theorem nativeSetReceiverCall_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V)
    (object scratch : Nat) (hash : V → Int) (request : NativeSetReceiverRequest V)
    (valid : NativeSetReceiverRequestValid dummy objectValue hash request) (receiver : NativeSetReceiverState V)
    (ready : NativeSetReceiverReady dummy objectValue object scratch receiver) :
    ∃ outcome result cost, NativeSetReceiverCall dummy objectValue object scratch hash request receiver outcome result cost := by
  obtain ⟨outcome, choice, result, cost, answer, source, native, path, post, ranges, rounds, slots, comparisons, costMatch⟩ :=
    nativeSetStoredCallClient_ready_exists receiver.allocations ready.allocationsValid receiver.heap ready.heapValid dummy dummyPositive dummyBound objectValue
      object receiver.table scratch hash (request.malloc receiver) (valid.allocator receiver ready.allocationsValid) receiver.state ready.represented ready.storage
      ready.allocation ready.countMatch ready.metadata ready.ranges request.query request.identity valid.entry request.adding
  exact ⟨outcome, result, cost, choice, answer, source, native, path, post, ranges, costMatch⟩

theorem nativeSetReceiverCall_source (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) (hash : V → Int)
    (request : NativeSetReceiverRequest V) (receiver : NativeSetReceiverState V)
    {outcome : Option PythonSetMutationBranch} {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost}
    (call : NativeSetReceiverCall dummy objectValue object scratch hash request receiver outcome result cost) :
    SourceSetStoredCallRun 16 hash nativeSetHashWord64 (request.malloc receiver) request.query request.identity request.adding receiver.state outcome result.state cost := by
  obtain ⟨choice, answer, source, rest⟩ := call
  exact source

theorem nativeSetReceiverCall_normal_ready (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) (hash : V → Int)
    (request : NativeSetReceiverRequest V) (receiver : NativeSetReceiverState V)
    {branch : PythonSetMutationBranch} {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost}
    (call : NativeSetReceiverCall dummy objectValue object scratch hash request receiver (some branch) result cost)
    (ready : NativeSetReceiverReady dummy objectValue object scratch receiver) :
    NativeSetReceiverReady dummy objectValue object scratch (nativeSetReceiverResult result) := by
  obtain ⟨choice, answer, source, native, path, post, ranges, costMatch⟩ := call
  rcases post with ⟨allocationsValid, heapValid, represented, storage, countMatch, allocation⟩
  exact ⟨allocationsValid, heapValid, represented, storage, countMatch, allocation,
    sourceSetMutationCallRun_metadata_valid 16 (by decide) hash nativeSetHashWord64 (request.malloc receiver) request.query request.identity
      (sourceSetStoredCallRun_project 16 hash nativeSetHashWord64 (request.malloc receiver) request.query request.identity source ready.countMatch) ready.allocation ready.metadata,
    ranges⟩

theorem nativeSetReceiverCall_normal_metadata (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) (hash : V → Int)
    (request : NativeSetReceiverRequest V) (receiver : NativeSetReceiverState V)
    {branch : PythonSetMutationBranch} {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost}
    (call : NativeSetReceiverCall dummy objectValue object scratch hash request receiver (some branch) result cost)
    (ready : NativeSetReceiverReady dummy objectValue object scratch receiver) :
    result.state.metadata = pythonSetMetadataStep receiver.state.metadata branch := by
  have after := nativeSetReceiverCall_normal_ready dummy objectValue object scratch hash request receiver call ready
  have source := nativeSetReceiverCall_source dummy objectValue object scratch hash request receiver call
  have finalMatch : result.state.metadata = sourceSetProbeMetadata result.state.array.entries := after.countMatch
  rw [finalMatch, ready.countMatch]
  exact sourceSetMutationCallRun_metadata 16 (by decide) hash nativeSetHashWord64 (request.malloc receiver) request.query request.identity
    (sourceSetStoredCallRun_project 16 hash nativeSetHashWord64 (request.malloc receiver) request.query request.identity source ready.countMatch) ready.allocation ready.metadata

inductive NativeSetReceiverOutcome (V : Type u) where
  | finished (receiver : NativeSetReceiverState V)
  | memoryError (before after : NativeSetReceiverState V)

@[expose] def nativeSetReceiverPrefix : NativeSetReceiverOutcome V → NativeSetReceiverState V
  | .finished receiver | .memoryError receiver _ => receiver

@[expose] def nativeSetReceiverReturned : NativeSetReceiverOutcome V → NativeSetReceiverState V
  | .finished receiver | .memoryError _ receiver => receiver

@[expose] def nativeSetReceiverFailed : NativeSetReceiverOutcome V → Bool
  | .finished _ => false
  | .memoryError _ _ => true

inductive NativeSetReceiverRun (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) (hash : V → Int) :
    List (NativeSetReceiverRequest V) → NativeSetReceiverState V → List PythonSetMutationBranch → NativeSetReceiverOutcome V → List SourceSetCallCost → Prop where
  | done (receiver : NativeSetReceiverState V) : NativeSetReceiverRun dummy objectValue object scratch hash [] receiver [] (.finished receiver) []
  | next {request : NativeSetReceiverRequest V} {rest : List (NativeSetReceiverRequest V)} {receiver : NativeSetReceiverState V}
      {result : NativeSetResizeDriverResult V} {branch : PythonSetMutationBranch} {cost : SourceSetCallCost} {branches : List PythonSetMutationBranch}
      {outcome : NativeSetReceiverOutcome V} {costs : List SourceSetCallCost} :
      NativeSetReceiverCall dummy objectValue object scratch hash request receiver (some branch) result cost →
      NativeSetReceiverRun dummy objectValue object scratch hash rest (nativeSetReceiverResult result) branches outcome costs →
      NativeSetReceiverRun dummy objectValue object scratch hash (request :: rest) receiver (branch :: branches) outcome (cost :: costs)
  | memoryError {request : NativeSetReceiverRequest V} {rest : List (NativeSetReceiverRequest V)} {receiver : NativeSetReceiverState V}
      {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost} :
      NativeSetReceiverCall dummy objectValue object scratch hash request receiver none result cost →
      NativeSetReceiverRun dummy objectValue object scratch hash (request :: rest) receiver [] (.memoryError receiver (nativeSetReceiverResult result)) [cost]

theorem nativeSetReceiverRun_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V)
    (object scratch : Nat) (hash : V → Int) (requests : List (NativeSetReceiverRequest V))
    (valid : ∀ request, request ∈ requests → NativeSetReceiverRequestValid dummy objectValue hash request)
    (receiver : NativeSetReceiverState V) (ready : NativeSetReceiverReady dummy objectValue object scratch receiver) :
    ∃ branches outcome costs, NativeSetReceiverRun dummy objectValue object scratch hash requests receiver branches outcome costs := by
  induction requests generalizing receiver with
  | nil => exact ⟨[], .finished receiver, [], .done receiver⟩
  | cons request rest ih =>
    obtain ⟨answer, result, cost, call⟩ := nativeSetReceiverCall_exists dummy dummyPositive dummyBound objectValue object scratch hash request (valid request List.mem_cons_self) receiver ready
    cases answer with
    | none => exact ⟨[], .memoryError receiver (nativeSetReceiverResult result), [cost], .memoryError call⟩
    | some branch =>
      have after := nativeSetReceiverCall_normal_ready dummy objectValue object scratch hash request receiver call ready
      obtain ⟨branches, outcome, costs, tail⟩ := ih (fun other present => valid other (List.mem_cons_of_mem request present)) (nativeSetReceiverResult result) after
      exact ⟨branch :: branches, outcome, cost :: costs, .next call tail⟩

theorem nativeSetReceiverRun_prefix_ready (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) (hash : V → Int)
    {requests : List (NativeSetReceiverRequest V)} {receiver : NativeSetReceiverState V} {branches : List PythonSetMutationBranch}
    {outcome : NativeSetReceiverOutcome V} {costs : List SourceSetCallCost}
    (run : NativeSetReceiverRun dummy objectValue object scratch hash requests receiver branches outcome costs) :
    NativeSetReceiverReady dummy objectValue object scratch receiver → NativeSetReceiverReady dummy objectValue object scratch (nativeSetReceiverPrefix outcome) := by
  induction run with
  | done | memoryError call => exact id
  | @next request rest receiver result branch cost branches outcome costs call tail ih =>
    intro ready
    exact ih (nativeSetReceiverCall_normal_ready dummy objectValue object scratch hash request receiver call ready)

theorem nativeSetReceiverRun_prefix_metadata (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) (hash : V → Int)
    {requests : List (NativeSetReceiverRequest V)} {receiver : NativeSetReceiverState V} {branches : List PythonSetMutationBranch}
    {outcome : NativeSetReceiverOutcome V} {costs : List SourceSetCallCost}
    (run : NativeSetReceiverRun dummy objectValue object scratch hash requests receiver branches outcome costs) :
    NativeSetReceiverReady dummy objectValue object scratch receiver →
      (nativeSetReceiverPrefix outcome).state.metadata = (pythonSetMetadataWalk receiver.state.metadata branches).finalState := by
  induction run with
  | done | memoryError call => intro _; rfl
  | @next request rest receiver result branch cost branches outcome costs call tail ih =>
    intro ready
    have step := nativeSetReceiverCall_normal_metadata dummy objectValue object scratch hash request receiver call ready
    change _ = (pythonSetMetadataWalk (pythonSetMetadataStep receiver.state.metadata branch) branches).finalState
    rw [← step]
    exact ih (nativeSetReceiverCall_normal_ready dummy objectValue object scratch hash request receiver call ready)

theorem nativeSetReceiverRun_call_count (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) (hash : V → Int)
    {requests : List (NativeSetReceiverRequest V)} {receiver : NativeSetReceiverState V} {branches : List PythonSetMutationBranch}
    {outcome : NativeSetReceiverOutcome V} {costs : List SourceSetCallCost}
    (run : NativeSetReceiverRun dummy objectValue object scratch hash requests receiver branches outcome costs) :
    costs.length = branches.length + if nativeSetReceiverFailed outcome then 1 else 0 := by
  induction run with
  | done | memoryError call => rfl
  | next call tail ih => simp only [List.length_cons]; omega

theorem nativeSetReceiverRun_returned_capacity (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) (hash : V → Int)
    {requests : List (NativeSetReceiverRequest V)} {receiver : NativeSetReceiverState V} {branches : List PythonSetMutationBranch}
    {outcome : NativeSetReceiverOutcome V} {costs : List SourceSetCallCost}
    (run : NativeSetReceiverRun dummy objectValue object scratch hash requests receiver branches outcome costs) :
    NativeSetReceiverReady dummy objectValue object scratch receiver →
      (nativeSetReceiverReturned outcome).state.array.entries.length = (nativeSetReceiverPrefix outcome).state.array.entries.length := by
  induction run with
  | done => intro _; rfl
  | @memoryError request rest receiver result cost call =>
    intro ready
    have source := nativeSetReceiverCall_source dummy objectValue object scratch hash request receiver call
    exact (sourceSetMutationCallRun_error_write 16 hash nativeSetHashWord64 (request.malloc receiver) request.query request.identity
      (sourceSetStoredCallRun_project 16 hash nativeSetHashWord64 (request.malloc receiver) request.query request.identity source ready.countMatch) ready.allocation.1).2.1
  | @next request rest receiver result branch cost branches outcome costs call tail ih =>
    intro ready
    exact ih (nativeSetReceiverCall_normal_ready dummy objectValue object scratch hash request receiver call ready)

theorem nativeSetReceiverRun_returned_fields (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) (hash : V → Int)
    {requests : List (NativeSetReceiverRequest V)} {receiver : NativeSetReceiverState V} {branches : List PythonSetMutationBranch}
    {outcome : NativeSetReceiverOutcome V} {costs : List SourceSetCallCost}
    (run : NativeSetReceiverRun dummy objectValue object scratch hash requests receiver branches outcome costs) :
    NativeSetReceiverReady dummy objectValue object scratch receiver →
      NativeWordAllocationsValid (nativeSetReceiverReturned outcome).allocations ∧ NativeWordHeapValid (nativeSetReceiverReturned outcome).heap ∧
      NativeSetStoredWords (nativeSetReceiverReturned outcome).heap dummy objectValue object (nativeSetReceiverReturned outcome).table (nativeSetReceiverReturned outcome).state ∧
      NativeSetStorage (nativeSetReceiverReturned outcome).allocations object (nativeSetReceiverReturned outcome).table (nativeSetReceiverReturned outcome).state.array.entries.length ∧
      SourceSetStoredMatches (nativeSetReceiverReturned outcome).state ∧
      NativeSetCallReady (nativeSetReceiverReturned outcome).allocations object (nativeSetReceiverReturned outcome).table (nativeSetReceiverReturned outcome).state.array.entries.length scratch := by
  induction run with
  | done => intro ready; exact ⟨ready.allocationsValid, ready.heapValid, ready.represented, ready.storage, ready.countMatch, ready.ranges⟩
  | memoryError call =>
    intro _
    obtain ⟨choice, answer, source, native, path, post, ranges, costs⟩ := call
    exact ⟨post.1, post.2.1, post.2.2.1, post.2.2.2.1, post.2.2.2.2.1, ranges⟩
  | @next request rest receiver result branch cost branches outcome costs call tail ih =>
    intro ready
    exact ih (nativeSetReceiverCall_normal_ready dummy objectValue object scratch hash request receiver call ready)

theorem nativeSetReceiverCall_error_fields (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) (hash : V → Int)
    (request : NativeSetReceiverRequest V) (receiver : NativeSetReceiverState V)
    {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost}
    (call : NativeSetReceiverCall dummy objectValue object scratch hash request receiver none result cost) :
    request.adding = true ∧ result.heap (object + 16) = some (receiver.state.metadata.filled + 1) ∧
      result.heap (object + 24) = some (receiver.state.metadata.used + 1) ∧ result.heap (object + 32) = some (receiver.state.metadata.capacity - 1) ∧
      result.heap (object + 40) = some result.destination ∧ cost.resizeScans = 0 ∧ cost.resizeSlots = 0 ∧ cost.resizeRounds = 0 := by
  obtain ⟨choice, answer, source, native, path, post, rest⟩ := call
  exact nativeSetStoredCallClient_error_fields result.heap dummy objectValue object result.destination hash (request.malloc receiver) request.query request.identity source post.2.2.1

theorem nativeSetReceiverRun_calls_bounded (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) (hash : V → Int)
    {requests : List (NativeSetReceiverRequest V)} {receiver : NativeSetReceiverState V} {branches : List PythonSetMutationBranch}
    {outcome : NativeSetReceiverOutcome V} {costs : List SourceSetCallCost}
    (run : NativeSetReceiverRun dummy objectValue object scratch hash requests receiver branches outcome costs) : costs.length ≤ requests.length := by
  induction run with
  | done => exact Nat.zero_le _
  | memoryError call => change 1 ≤ _ + 1; omega
  | next call tail ih => simp only [List.length_cons]; omega

theorem nativeSetReceiverRun_prefix_invariant (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat) (hash : V → Int)
    {requests : List (NativeSetReceiverRequest V)} {receiver : NativeSetReceiverState V} {branches : List PythonSetMutationBranch}
    {outcome : NativeSetReceiverOutcome V} {costs : List SourceSetCallCost}
    (run : NativeSetReceiverRun dummy objectValue object scratch hash requests receiver branches outcome costs) :
    (∀ request, request ∈ requests → NativeSetEntryValid dummy objectValue (.active request.query request.identity (hash request.query))) →
    NativeSetReceiverReady dummy objectValue object scratch receiver → SourceSetArrayValid 16 hash nativeSetHashWord64 objectValue receiver.state.array →
    SourceSetArrayValid 16 hash nativeSetHashWord64 objectValue (nativeSetReceiverPrefix outcome).state.array := by
  induction run with
  | done | memoryError call => intro _ _ valid; exact valid
  | @next request rest receiver result branch cost branches outcome costs call tail ih =>
    intro entries ready valid
    have source := nativeSetReceiverCall_source dummy objectValue object scratch hash request receiver call
    have afterValid := nativeSetStoredCallClient_normal_valid hash (request.malloc receiver) request.query request.identity dummy objectValue
      (entries request List.mem_cons_self) source ready.countMatch valid
    exact ih (fun other present => entries other (List.mem_cons_of_mem request present))
      (nativeSetReceiverCall_normal_ready dummy objectValue object scratch hash request receiver call ready) afterValid

end LNF.Reducible
