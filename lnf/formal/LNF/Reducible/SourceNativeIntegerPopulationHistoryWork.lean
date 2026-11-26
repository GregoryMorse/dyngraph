module

public import LNF.Reducible.SourceNativeIntegerPopulationHistory

public section

/-! Actual finite histories retain current initialized counts and owning
population, complete the planned query list on normal return, and inherit
the source birth/peak-capacity bound. No completed history or future budget
is an existence input; primitive allocator freshness remains an interface. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerPopulationHistoryRun_finished_plan (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (allocator : List NativeWordBuffer → Nat → Option Nat)
    {queries : List Nat} {before final : NativeIntegerPopulationContext} {outcome : SourceSetStoredOutcome Int}
    {events : List NativeAtomicByteEvent} {requests : List (SourceSetRequest Int)} {branches : List PythonSetMutationBranch} {costs : List SourceSetCallCost}
    (run : NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator queries before final outcome events requests branches costs) :
    ∀ state, outcome = .finished state → requests.map SourceSetRequest.identity = queries := by
  induction run with
  | done before => intro state returned; rfl
  | failed selected call => intro state returned; cases returned
  | next selected call tail ih => intro state returned; exact congrArg (List.cons _) (ih state returned)

theorem nativeIntegerPopulationHistoryRun_call_count (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (allocator : List NativeWordBuffer → Nat → Option Nat)
    {queries : List Nat} {before final : NativeIntegerPopulationContext} {outcome : SourceSetStoredOutcome Int}
    {events : List NativeAtomicByteEvent} {requests : List (SourceSetRequest Int)} {branches : List PythonSetMutationBranch} {costs : List SourceSetCallCost}
    (run : NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator queries before final outcome events requests branches costs) :
    costs.length = requests.length ∧ requests.length ≤ queries.length := by
  have actual := nativeIntegerPopulationHistoryRun_prefix scratch longHashSymbol pool external allocator run
  exact ⟨actual.2, by simpa only [List.length_map] using actual.1.length_le⟩

theorem nativeIntegerPopulationHistoryRun_reference_room (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (allocator : List NativeWordBuffer → Nat → Option Nat)
    {queries : List Nat} {before final : NativeIntegerPopulationContext} {outcome : SourceSetStoredOutcome Int}
    {events : List NativeAtomicByteEvent} {requests : List (SourceSetRequest Int)} {branches : List PythonSetMutationBranch} {costs : List SourceSetCallCost}
    (run : NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator queries before final outcome events requests branches costs)
    (initial : NativeIntegerPopulationCurrent scratch longHashSymbol pool external before) :
    (∀ pointer, pool pointer → final.parameters.counts pointer + 2 < 2 ^ 63) ∧
      ∀ pointer, pool pointer → nativeAlignedByteWordHeap final.heap pointer =
        some ((external.map Prod.snd).count pointer + (sourceSetOwnedIdentities final.state.array.entries).count pointer) := by
  have current := nativeIntegerPopulationHistoryRun_current scratch longHashSymbol pool external allocator run initial
  have room := nativeIntegerReferenceMatches_room final.allocations current.allocationsValid final.heap current.heapValid final.parameters final.state.array.entries pool external
    current.externalFields current.represented.2.2.2.2.1 current.storage.2.1 current.externalGeometry.tableSeparate current.referenceMatching
  refine ⟨room, ?_⟩
  intro pointer present
  rw [← current.referenceMatching pointer present]
  exact (current.bank.references pointer present).countRead

theorem nativeIntegerPopulationHistoryRun_birth_capacity (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (allocator : List NativeWordBuffer → Nat → Option Nat)
    {queries : List Nat} {before final : NativeIntegerPopulationContext} {outcome : SourceSetStoredOutcome Int}
    {events : List NativeAtomicByteEvent} {requests : List (SourceSetRequest Int)} {branches : List PythonSetMutationBranch} {costs : List SourceSetCallCost}
    (run : NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator queries before final outcome events requests branches costs)
    (born : before.state = sourceSetStoredBirth) :
    final.state.array.entries.length ≤ 8 + 8 * (pythonSetMetadataHistory branches).peakUsed := by
  have source := nativeIntegerPopulationHistoryRun_source scratch longHashSymbol pool external allocator run
  rw [born] at source
  have bound := sourceSetStoredCallsRun_birth_capacity 16 (by decide) pythonLongHash nativeSetHashWord64 source
  rw [nativeIntegerPopulationHistoryRun_returned scratch longHashSymbol pool external allocator run] at bound
  exact bound

theorem nativePinnedIntegerPopulationHistory_exists (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (allocator : List NativeWordBuffer → Nat → Option Nat)
    (provenance : ∀ allocations, NativeWordAllocationsValid allocations → NativeSetMallocProvenance allocations (allocator allocations))
    (queries : List Nat) (registered : ∀ query, query ∈ queries → pool query)
    (before : NativeIntegerPopulationContext) (ready : NativeIntegerPopulationReady scratch longHashSymbol pool external before) :
    ∃ final outcome events requests branches costs,
      NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator queries before final outcome events requests branches costs ∧
      NativeAtomicByteRun before.allocations before.heap events final.allocations final.heap ∧
      SourceSetStoredCallsRun 16 pythonLongHash nativeSetHashWord64 requests before.state branches outcome costs ∧
      NativeIntegerPopulationCurrent scratch longHashSymbol pool external final ∧
      sourceSetStoredReturned outcome = final.state ∧
      (∀ pointer, pool pointer → nativeLongDecodedValue final.heap pointer = nativeLongDecodedValue before.heap pointer) ∧
      (∀ request, request ∈ requests → pool request.identity ∧ request.adding = true ∧ request.query = nativeLongDecodedValue before.heap request.identity) ∧
      (requests.map SourceSetRequest.identity).IsPrefix queries ∧ costs.length = requests.length ∧ requests.length ≤ queries.length ∧
      (∀ pointer, pool pointer → final.parameters.counts pointer + 2 < 2 ^ 63) ∧
      (∀ pointer, pool pointer → nativeAlignedByteWordHeap final.heap pointer =
        some ((external.map Prod.snd).count pointer + (sourceSetOwnedIdentities final.state.array.entries).count pointer)) ∧
      (∀ state, outcome = .finished state → NativeIntegerPopulationReady scratch longHashSymbol pool external final ∧ requests.map SourceSetRequest.identity = queries) ∧
      (before.state = sourceSetStoredBirth → final.state.array.entries.length ≤ 8 + 8 * (pythonSetMetadataHistory branches).peakUsed) := by
  obtain ⟨final, outcome, events, requests, branches, costs, run⟩ :=
    nativeIntegerPopulationHistoryRun_exists scratch longHashSymbol pool external allocator provenance queries registered before ready
  have actualPrefix := nativeIntegerPopulationHistoryRun_prefix scratch longHashSymbol pool external allocator run
  have actualCount := nativeIntegerPopulationHistoryRun_call_count scratch longHashSymbol pool external allocator run
  have references := nativeIntegerPopulationHistoryRun_reference_room scratch longHashSymbol pool external allocator run ready.current
  exact ⟨final, outcome, events, requests, branches, costs, run,
    nativeIntegerPopulationHistoryRun_atomic scratch longHashSymbol pool external allocator run,
    nativeIntegerPopulationHistoryRun_source scratch longHashSymbol pool external allocator run,
    nativeIntegerPopulationHistoryRun_current scratch longHashSymbol pool external allocator run ready.current,
    nativeIntegerPopulationHistoryRun_returned scratch longHashSymbol pool external allocator run,
    nativeIntegerPopulationHistoryRun_values scratch longHashSymbol pool external allocator run,
    nativeIntegerPopulationHistoryRun_requests scratch longHashSymbol pool external allocator run,
    actualPrefix.1, actualCount.1, actualCount.2, references.1, references.2,
    fun state returned => ⟨nativeIntegerPopulationHistoryRun_normal scratch longHashSymbol pool external allocator run ready state returned,
      nativeIntegerPopulationHistoryRun_finished_plan scratch longHashSymbol pool external allocator run state returned⟩,
    nativeIntegerPopulationHistoryRun_birth_capacity scratch longHashSymbol pool external allocator run⟩

end LNF.Reducible
