module

public import LNF.Reducible.SourceNativeIntegerPopulationCall

public section

/-! Finite selected-query calls use their actual current receiver, heap,
counts and primitive allocation responses. Normal calls continue; the first
allocation failure retains its partial state and stops. Literal individual
hash/probe/native/source packets stay ordered throughout the same history. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeIntegerPopulationRequest (before : NativeIntegerPopulationContext) (query : Nat)
    (allocator : List NativeWordBuffer → Nat → Option Nat) : SourceSetRequest Int :=
  ⟨true, nativeLongDecodedValue before.heap query, query, allocator before.allocations⟩

inductive NativeIntegerPopulationHistoryRun (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (allocator : List NativeWordBuffer → Nat → Option Nat) :
    List Nat → NativeIntegerPopulationContext → NativeIntegerPopulationContext → SourceSetStoredOutcome Int →
      List NativeAtomicByteEvent → List (SourceSetRequest Int) → List PythonSetMutationBranch → List SourceSetCallCost → Prop where
  | done (before : NativeIntegerPopulationContext) :
      NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator [] before before (.finished before.state) [] [] [] []
  | failed {query : Nat} {rest : List Nat} {before : NativeIntegerPopulationContext} {result : NativeSetResizeDriverResult Int}
      {after : NativeByteHeap} {hashEvents : List NativeByteMemoryEvent} {addEvents : List NativeAtomicByteEvent}
      {cost : SourceSetCallCost} {answer : Nat × Bool} {probeEvents : List NativeAtomicByteEvent} :
      pool query →
      NativeIntegerPopulationCallRun scratch longHashSymbol pool external (nativeIntegerPopulationSelect before query)
        (allocator before.allocations) none result after hashEvents addEvents cost answer probeEvents →
      NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator (query :: rest) before
        (nativeIntegerPopulationNext (nativeIntegerPopulationSelect before query) none result after)
        (.memoryError before.state result.state) (hashEvents.map nativeAtomicScalarEvent ++ addEvents)
        [nativeIntegerPopulationRequest before query allocator] [] [cost]
  | next {query : Nat} {rest : List Nat} {before final : NativeIntegerPopulationContext} {result : NativeSetResizeDriverResult Int}
      {after : NativeByteHeap} {branch : PythonSetMutationBranch} {hashEvents : List NativeByteMemoryEvent} {addEvents events : List NativeAtomicByteEvent}
      {cost : SourceSetCallCost} {answer : Nat × Bool} {probeEvents : List NativeAtomicByteEvent} {requests : List (SourceSetRequest Int)}
      {branches : List PythonSetMutationBranch} {costs : List SourceSetCallCost} {outcome : SourceSetStoredOutcome Int} :
      pool query →
      NativeIntegerPopulationCallRun scratch longHashSymbol pool external (nativeIntegerPopulationSelect before query)
        (allocator before.allocations) (some branch) result after hashEvents addEvents cost answer probeEvents →
      NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator rest
        (nativeIntegerPopulationNext (nativeIntegerPopulationSelect before query) (some branch) result after) final outcome events requests branches costs →
      NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator (query :: rest) before final outcome
        ((hashEvents.map nativeAtomicScalarEvent ++ addEvents) ++ events)
        (nativeIntegerPopulationRequest before query allocator :: requests) (branch :: branches) (cost :: costs)

theorem nativeIntegerPopulationHistoryRun_atomic (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (allocator : List NativeWordBuffer → Nat → Option Nat)
    {queries : List Nat} {before final : NativeIntegerPopulationContext} {outcome : SourceSetStoredOutcome Int}
    {events : List NativeAtomicByteEvent} {requests : List (SourceSetRequest Int)} {branches : List PythonSetMutationBranch} {costs : List SourceSetCallCost}
    (run : NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator queries before final outcome events requests branches costs) :
    NativeAtomicByteRun before.allocations before.heap events final.allocations final.heap := by
  induction run with
  | done before => exact .done before.allocations before.heap
  | failed selected call => exact call.packet
  | next selected call tail ih => exact nativeAtomicByteRun_append call.packet ih

theorem nativeIntegerPopulationHistoryRun_source (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (allocator : List NativeWordBuffer → Nat → Option Nat)
    {queries : List Nat} {before final : NativeIntegerPopulationContext} {outcome : SourceSetStoredOutcome Int}
    {events : List NativeAtomicByteEvent} {requests : List (SourceSetRequest Int)} {branches : List PythonSetMutationBranch} {costs : List SourceSetCallCost}
    (run : NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator queries before final outcome events requests branches costs) :
    SourceSetStoredCallsRun 16 pythonLongHash nativeSetHashWord64 requests before.state branches outcome costs := by
  induction run with
  | done before => exact .done before.state
  | failed selected call => exact .memoryError call.source
  | next selected call tail ih => exact .next call.source ih

theorem nativeIntegerPopulationHistoryRun_current (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (allocator : List NativeWordBuffer → Nat → Option Nat)
    {queries : List Nat} {before final : NativeIntegerPopulationContext} {outcome : SourceSetStoredOutcome Int}
    {events : List NativeAtomicByteEvent} {requests : List (SourceSetRequest Int)} {branches : List PythonSetMutationBranch} {costs : List SourceSetCallCost}
    (run : NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator queries before final outcome events requests branches costs) :
    NativeIntegerPopulationCurrent scratch longHashSymbol pool external before → NativeIntegerPopulationCurrent scratch longHashSymbol pool external final := by
  induction run with
  | done before => exact id
  | failed selected call => intro initial; exact call.current
  | next selected call tail ih => intro initial; exact ih call.current

theorem nativeIntegerPopulationHistoryRun_normal (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (allocator : List NativeWordBuffer → Nat → Option Nat)
    {queries : List Nat} {before final : NativeIntegerPopulationContext} {outcome : SourceSetStoredOutcome Int}
    {events : List NativeAtomicByteEvent} {requests : List (SourceSetRequest Int)} {branches : List PythonSetMutationBranch} {costs : List SourceSetCallCost}
    (run : NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator queries before final outcome events requests branches costs) :
    NativeIntegerPopulationReady scratch longHashSymbol pool external before → ∀ state, outcome = .finished state →
      NativeIntegerPopulationReady scratch longHashSymbol pool external final := by
  induction run with
  | done before => intro initial state returned; exact initial
  | failed selected call => intro initial state returned; cases returned
  | @next query rest before final result after branch hashEvents addEvents events cost answer probeEvents requests branches costs outcome selected call tail ih =>
    intro initial state returned
    exact ih (call.normal branch rfl) state returned

theorem nativeIntegerPopulationHistoryRun_returned (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (allocator : List NativeWordBuffer → Nat → Option Nat)
    {queries : List Nat} {before final : NativeIntegerPopulationContext} {outcome : SourceSetStoredOutcome Int}
    {events : List NativeAtomicByteEvent} {requests : List (SourceSetRequest Int)} {branches : List PythonSetMutationBranch} {costs : List SourceSetCallCost}
    (run : NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator queries before final outcome events requests branches costs) :
    sourceSetStoredReturned outcome = final.state := by
  induction run with
  | done before | failed selected call => rfl
  | next selected call tail ih => exact ih

theorem nativeIntegerPopulationHistoryRun_values (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (allocator : List NativeWordBuffer → Nat → Option Nat)
    {queries : List Nat} {before final : NativeIntegerPopulationContext} {outcome : SourceSetStoredOutcome Int}
    {events : List NativeAtomicByteEvent} {requests : List (SourceSetRequest Int)} {branches : List PythonSetMutationBranch} {costs : List SourceSetCallCost}
    (run : NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator queries before final outcome events requests branches costs) :
    ∀ pointer, pool pointer → nativeLongDecodedValue final.heap pointer = nativeLongDecodedValue before.heap pointer := by
  induction run with
  | done before => intro pointer present; rfl
  | failed selected call => exact call.values
  | next selected call tail ih => intro pointer present; exact (ih pointer present).trans (call.values pointer present)

theorem nativeIntegerPopulationHistoryRun_requests (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (allocator : List NativeWordBuffer → Nat → Option Nat)
    {queries : List Nat} {before final : NativeIntegerPopulationContext} {outcome : SourceSetStoredOutcome Int}
    {events : List NativeAtomicByteEvent} {requests : List (SourceSetRequest Int)} {branches : List PythonSetMutationBranch} {costs : List SourceSetCallCost}
    (run : NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator queries before final outcome events requests branches costs) :
    ∀ request, request ∈ requests → pool request.identity ∧ request.adding = true ∧ request.query = nativeLongDecodedValue before.heap request.identity := by
  induction run with
  | done before => intro request member; cases member
  | failed selected call =>
    intro request member
    have same := List.eq_of_mem_singleton member; subst request
    exact ⟨selected, rfl, rfl⟩
  | next selected call tail ih =>
    intro request member
    rcases List.mem_cons.mp member with same | later
    · subst request; exact ⟨selected, rfl, rfl⟩
    · have retained := ih request later
      exact ⟨retained.1, retained.2.1, retained.2.2.trans (call.values request.identity retained.1)⟩

theorem nativeIntegerPopulationHistoryRun_prefix (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (allocator : List NativeWordBuffer → Nat → Option Nat)
    {queries : List Nat} {before final : NativeIntegerPopulationContext} {outcome : SourceSetStoredOutcome Int}
    {events : List NativeAtomicByteEvent} {requests : List (SourceSetRequest Int)} {branches : List PythonSetMutationBranch} {costs : List SourceSetCallCost}
    (run : NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator queries before final outcome events requests branches costs) :
    (requests.map SourceSetRequest.identity).IsPrefix queries ∧ costs.length = requests.length := by
  induction run with
  | done before => exact ⟨⟨[], rfl⟩, rfl⟩
  | @failed query rest before result after hashEvents addEvents cost answer probeEvents selected call => exact ⟨⟨rest, rfl⟩, rfl⟩
  | next selected call tail ih =>
    obtain ⟨unused, prefixEvidence⟩ := ih.1
    exact ⟨⟨unused, by simpa only [List.map_cons, nativeIntegerPopulationRequest, List.cons_append] using congrArg (List.cons _) prefixEvidence⟩,
      by simpa only [List.length_cons] using congrArg Nat.succ ih.2⟩

theorem nativeIntegerPopulationHistoryRun_exists (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (allocator : List NativeWordBuffer → Nat → Option Nat)
    (provenance : ∀ allocations, NativeWordAllocationsValid allocations → NativeSetMallocProvenance allocations (allocator allocations))
    (queries : List Nat) :
    (∀ query, query ∈ queries → pool query) → ∀ before,
      NativeIntegerPopulationReady scratch longHashSymbol pool external before →
      ∃ final outcome events requests branches costs,
        NativeIntegerPopulationHistoryRun scratch longHashSymbol pool external allocator queries before final outcome events requests branches costs := by
  induction queries with
  | nil => intro registered before ready; exact ⟨before, .finished before.state, [], [], [], [], .done before⟩
  | cons query rest ih =>
    intro registered before ready
    have selected := registered query List.mem_cons_self
    have selectedReady := nativeIntegerPopulationReady_select scratch longHashSymbol pool external before ready query
    obtain ⟨outcome, result, after, hashEvents, addEvents, cost, answer, probeEvents, call⟩ :=
      nativeIntegerPopulationCallRun_exists scratch longHashSymbol pool external (nativeIntegerPopulationSelect before query) selectedReady selected
        (allocator before.allocations) (provenance before.allocations ready.current.allocationsValid)
    cases outcome with
    | none => exact ⟨_, _, _, _, _, _, .failed selected call⟩
    | some branch =>
      obtain ⟨final, outcome, events, requests, branches, costs, tail⟩ := ih
        (fun other member => registered other (List.mem_cons_of_mem query member))
        (nativeIntegerPopulationNext (nativeIntegerPopulationSelect before query) (some branch) result after) (call.normal branch rfl)
      exact ⟨final, outcome, _, _, _, _, .next selected call tail⟩

end LNF.Reducible
