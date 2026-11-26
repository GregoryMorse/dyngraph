module

public import LNF.Reducible.SourceNativeIntegerGraphPopulationHistory

public section

/-! Actual graph-wide histories retain their complete current population,
source birth capacities and exact native count reads. Call counts and source
lookup/resize work come from the SAME call bodies and observed record history. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerGraphPopulationHistoryRun_requests (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    {plan executed : List NativeIntegerGraphAddChoice} {before final : NativeIntegerGraphPopulationContext} {failed : Bool}
    {events : List NativeAtomicByteEvent} {sourceEvents : List (SourceGraphSetEvent Int)} {costs : List SourceSetCallCost}
    (run : NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator plan before final failed events sourceEvents executed costs) :
    ∀ role node request, SourceGraphSetEvent.call role node request ∈ sourceEvents →
      pool request.identity ∧ request.adding = true ∧ request.query = nativeLongDecodedValue before.heap request.identity := by
  induction run with
  | done before => intro role node request member; cases member
  | failed selected call =>
    intro role node request member
    have same := List.eq_of_mem_singleton member
    cases same
    exact ⟨selected, rfl, rfl⟩
  | next selected call tail ih =>
    intro role node request member
    rcases List.mem_cons.mp member with same | later
    · cases same; exact ⟨selected, rfl, rfl⟩
    · have retained := ih role node request later
      exact ⟨retained.1, retained.2.1, retained.2.2.trans (call.values request.identity retained.1)⟩

theorem nativeIntegerGraphPopulationHistoryRun_call_count (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    {plan executed : List NativeIntegerGraphAddChoice} {before final : NativeIntegerGraphPopulationContext} {failed : Bool}
    {events : List NativeAtomicByteEvent} {sourceEvents : List (SourceGraphSetEvent Int)} {costs : List SourceSetCallCost}
    (run : NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator plan before final failed events sourceEvents executed costs) :
    costs.length = sourceEvents.length ∧ costs.length = executed.length ∧ costs.length ≤ plan.length := by
  have actual : costs.length = sourceEvents.length := by
    induction run with
    | done before | failed selected call => rfl
    | next selected call tail ih => simpa only [List.length_cons] using congrArg Nat.succ ih
  have prefixEvidence := nativeIntegerGraphPopulationHistoryRun_prefix scratch longHashSymbol pool objects roots allocator run
  exact ⟨actual, prefixEvidence.2.2, by rw [prefixEvidence.2.2]; exact prefixEvidence.1.length_le⟩

theorem nativeIntegerGraphPopulationHistoryRun_reference_room (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    {plan executed : List NativeIntegerGraphAddChoice} {before final : NativeIntegerGraphPopulationContext} {failed : Bool}
    {events : List NativeAtomicByteEvent} {sourceEvents : List (SourceGraphSetEvent Int)} {costs : List SourceSetCallCost}
    (run : NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator plan before final failed events sourceEvents executed costs)
    (initial : NativeIntegerGraphPopulationCurrent scratch longHashSymbol pool objects roots before) :
    (∀ pointer, pool pointer → final.parameters.counts pointer + 2 < 2 ^ 63) ∧
      ∀ object table state, final.records object = some (table, state) → ∀ pointer, pool pointer →
        nativeAlignedByteWordHeap final.heap pointer =
          some (((roots ++ nativeIntegerRegistryReferenceSlots final.records objects).map Prod.snd).count pointer) := by
  have current := nativeIntegerGraphPopulationHistoryRun_current scratch longHashSymbol pool objects roots allocator run initial
  refine ⟨nativeIntegerGraphPopulationCurrent_room scratch longHashSymbol pool objects roots final current, ?_⟩
  intro object table state member pointer registered
  rw [← current.matching pointer registered]
  exact ((current.banks object table state member).references pointer registered).countRead

theorem nativeIntegerGraphPopulationHistoryRun_birth_capacity (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    {plan executed : List NativeIntegerGraphAddChoice} {before final : NativeIntegerGraphPopulationContext} {failed : Bool}
    {events : List NativeAtomicByteEvent} {sourceEvents : List (SourceGraphSetEvent Int)} {costs : List SourceSetCallCost}
    (run : NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator plan before final failed events sourceEvents executed costs)
    (initial : NativeIntegerGraphPopulationCurrent scratch longHashSymbol pool objects roots before) :
    ∀ object record, final.graph.store object = some record → ∃ table,
      final.records object = some (table, sourceSetStoredReturned record.outcome) ∧
        (sourceSetStoredReturned record.outcome).array.entries.length ≤ 8 + 8 * (pythonSetMetadataHistory record.branches).peakUsed := by
  have current := nativeIntegerGraphPopulationHistoryRun_current scratch longHashSymbol pool objects roots allocator run initial
  intro object record found
  obtain ⟨table, matching⟩ := current.binding object record found
  exact ⟨table, matching, sourceSetStoredCallsRun_birth_capacity 16 (by decide) pythonLongHash nativeSetHashWord64 (current.graphValid.1 object record found).1⟩

theorem nativeIntegerGraphPopulationCallRun_lookup_cost (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    (choice : NativeIntegerGraphAddChoice) (before after : NativeIntegerGraphPopulationContext)
    (outcome : Option PythonSetMutationBranch) (events : List NativeAtomicByteEvent) (cost : SourceSetCallCost)
    (call : NativeIntegerGraphPopulationCallRun scratch longHashSymbol pool objects roots allocator choice before outcome after events cost)
    (initial : NativeIntegerGraphPopulationCurrent scratch longHashSymbol pool objects roots before) :
    let peak := (pythonSetMetadataHistory (sourceGraphSetObservedRecord before.graph choice.role choice.node).branches).peakUsed
    cost.lookupRounds ≤ 21 + 8 * peak ∧ cost.lookupPositions.length ≤ 10 * (21 + 8 * peak) ∧
      cost.equalityCalls ≤ cost.lookupPositions.length ∧ cost.resizeScans ≤ 8 + 8 * peak := by
  obtain ⟨object, table, state, record, result, heap, hashEvents, addEvents, answer, probeEvents,
      reference, found, present, completed, body, afterEq, eventsEq⟩ := call.body
  have origin := (initial.graphValid.1 object record found).1
  rw [completed] at origin
  have capacity := sourceSetStoredCallsRun_birth_capacity 16 (by decide) pythonLongHash nativeSetHashWord64 origin
  change state.array.entries.length ≤ 8 + 8 * (pythonSetMetadataHistory record.branches).peakUsed at capacity
  have observed : sourceGraphSetObservedRecord before.graph choice.role choice.node = record := by
    simp only [sourceGraphSetObservedRecord, reference, Option.bind_some, found, Option.getD_some]
  dsimp only
  rw [observed]
  have rounds : cost.lookupRounds ≤ 13 + state.array.entries.length := body.roundBound
  have positions : cost.lookupPositions.length ≤ 10 * (13 + state.array.entries.length) := body.positionBound
  have scans : cost.resizeScans ≤ state.array.entries.length := body.resizeScanBound
  refine ⟨by omega, ?_, body.comparisonBound, by omega⟩
  exact Nat.le_trans positions (Nat.mul_le_mul_left 10 (by omega))

theorem nativePinnedIntegerGraphPopulationHistory_exists (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    (provenance : ∀ allocations, NativeWordAllocationsValid allocations → NativeSetMallocProvenance allocations (allocator allocations))
    (plan : List NativeIntegerGraphAddChoice) (before : NativeIntegerGraphPopulationContext)
    (ready : NativeIntegerGraphPopulationReady scratch longHashSymbol pool objects roots before)
    (registered : ∀ choice, choice ∈ plan → pool choice.query ∧ ∃ object, before.graph.refs choice.role choice.node = some object) :
    ∃ final failed events sourceEvents executed costs,
      NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator plan before final failed events sourceEvents executed costs ∧
      NativeAtomicByteRun before.allocations before.heap events final.allocations final.heap ∧
      SourceGraphSetRun 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap) sourceEvents before.graph final.graph failed ∧
      NativeIntegerGraphPopulationCurrent scratch longHashSymbol pool objects roots final ∧
      (∀ pointer, pool pointer → nativeLongDecodedValue final.heap pointer = nativeLongDecodedValue before.heap pointer) ∧
      final.graph.refs = before.graph.refs ∧ executed.IsPrefix plan ∧ sourceEvents.filterMap nativeIntegerGraphEventChoice = executed ∧
      costs.length = sourceEvents.length ∧ costs.length = executed.length ∧ costs.length ≤ plan.length ∧
      (∀ role node request, SourceGraphSetEvent.call role node request ∈ sourceEvents →
        pool request.identity ∧ request.adding = true ∧ request.query = nativeLongDecodedValue before.heap request.identity) ∧
      (∀ pointer, pool pointer → final.parameters.counts pointer + 2 < 2 ^ 63) ∧
      (∀ object table state, final.records object = some (table, state) → ∀ pointer, pool pointer →
        nativeAlignedByteWordHeap final.heap pointer = some (((roots ++ nativeIntegerRegistryReferenceSlots final.records objects).map Prod.snd).count pointer)) ∧
      (∀ object record, final.graph.store object = some record → ∃ table,
        final.records object = some (table, sourceSetStoredReturned record.outcome) ∧
          (sourceSetStoredReturned record.outcome).array.entries.length ≤ 8 + 8 * (pythonSetMetadataHistory record.branches).peakUsed) ∧
      (failed = false → NativeIntegerGraphPopulationReady scratch longHashSymbol pool objects roots final ∧ executed = plan) := by
  obtain ⟨final, failed, events, sourceEvents, executed, costs, run⟩ :=
    nativeIntegerGraphPopulationHistoryRun_exists scratch longHashSymbol pool objects roots allocator provenance plan before ready registered
  have prefixEvidence := nativeIntegerGraphPopulationHistoryRun_prefix scratch longHashSymbol pool objects roots allocator run
  have count := nativeIntegerGraphPopulationHistoryRun_call_count scratch longHashSymbol pool objects roots allocator run
  have references := nativeIntegerGraphPopulationHistoryRun_reference_room scratch longHashSymbol pool objects roots allocator run ready.current
  exact ⟨final, failed, events, sourceEvents, executed, costs, run,
    nativeIntegerGraphPopulationHistoryRun_atomic scratch longHashSymbol pool objects roots allocator run,
    nativeIntegerGraphPopulationHistoryRun_source scratch longHashSymbol pool objects roots allocator run (nativeLongDecodedValue before.heap) (fun _ _ => rfl),
    nativeIntegerGraphPopulationHistoryRun_current scratch longHashSymbol pool objects roots allocator run ready.current,
    nativeIntegerGraphPopulationHistoryRun_values scratch longHashSymbol pool objects roots allocator run,
    nativeIntegerGraphPopulationHistoryRun_refs scratch longHashSymbol pool objects roots allocator run,
    prefixEvidence.1, prefixEvidence.2.1, count.1, count.2.1, count.2.2,
    nativeIntegerGraphPopulationHistoryRun_requests scratch longHashSymbol pool objects roots allocator run,
    references.1, references.2, nativeIntegerGraphPopulationHistoryRun_birth_capacity scratch longHashSymbol pool objects roots allocator run ready.current,
    fun returned => ⟨nativeIntegerGraphPopulationHistoryRun_normal scratch longHashSymbol pool objects roots allocator run ready returned,
      nativeIntegerGraphPopulationHistoryRun_complete scratch longHashSymbol pool objects roots allocator run returned⟩⟩

end LNF.Reducible
