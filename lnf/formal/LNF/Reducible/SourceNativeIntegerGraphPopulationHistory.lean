module

public import LNF.Reducible.SourceNativeIntegerGraphPopulationCall

public section

/-! Finite graph-wide plans use each actual current heap, receiver, count map
and allocator owner list. The first real allocation failure stops execution;
normal calls continue with the internally derived whole-registry readiness. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeIntegerGraphEventChoice : SourceGraphSetEvent Int → Option NativeIntegerGraphAddChoice
  | .birth _ _ _ => none
  | .call role node request => some ⟨role, node, request.identity⟩

inductive NativeIntegerGraphPopulationHistoryRun (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat) :
    List NativeIntegerGraphAddChoice → NativeIntegerGraphPopulationContext → NativeIntegerGraphPopulationContext → Bool →
      List NativeAtomicByteEvent → List (SourceGraphSetEvent Int) → List NativeIntegerGraphAddChoice → List SourceSetCallCost → Prop where
  | done (before : NativeIntegerGraphPopulationContext) :
      NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator [] before before false [] [] [] []
  | failed {choice : NativeIntegerGraphAddChoice} {rest : List NativeIntegerGraphAddChoice}
      {before after : NativeIntegerGraphPopulationContext} {events : List NativeAtomicByteEvent} {cost : SourceSetCallCost} :
      pool choice.query →
      NativeIntegerGraphPopulationCallRun scratch longHashSymbol pool objects roots allocator choice before none after events cost →
      NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator (choice :: rest) before after true events
        [.call choice.role choice.node (nativeIntegerGraphPopulationRequest before choice allocator)] [choice] [cost]
  | next {choice : NativeIntegerGraphAddChoice} {rest : List NativeIntegerGraphAddChoice}
      {before middle final : NativeIntegerGraphPopulationContext} {branch : PythonSetMutationBranch}
      {firstEvents events : List NativeAtomicByteEvent} {cost : SourceSetCallCost} {failed : Bool}
      {sourceEvents : List (SourceGraphSetEvent Int)} {executed : List NativeIntegerGraphAddChoice} {costs : List SourceSetCallCost} :
      pool choice.query →
      NativeIntegerGraphPopulationCallRun scratch longHashSymbol pool objects roots allocator choice before (some branch) middle firstEvents cost →
      NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator rest middle final failed events sourceEvents executed costs →
      NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator (choice :: rest) before final failed (firstEvents ++ events)
        (.call choice.role choice.node (nativeIntegerGraphPopulationRequest before choice allocator) :: sourceEvents) (choice :: executed) (cost :: costs)

theorem sourceGraphSetStep_call_value_transport (oldValue newValue : Nat → Int)
    {role : Bool} {node : Int} {request : SourceSetRequest Int} {before after : SourceGraphSetState Int} {failed : Bool}
    (step : SourceGraphSetStep 16 pythonLongHash nativeSetHashWord64 oldValue (.call role node request) before after failed)
    (agreement : newValue request.identity = request.query) :
    SourceGraphSetStep 16 pythonLongHash nativeSetHashWord64 newValue (.call role node request) before after failed := by
  cases step with
  | call state role node receiver record request before after branch cost reference found ready oldAgreement run =>
    exact SourceGraphSetStep.call (elementBytes := 16) (hash := pythonLongHash) (hashWord := nativeSetHashWord64) (objectValue := newValue)
      _ role node receiver record request before after branch cost reference found ready agreement run

theorem nativeIntegerGraphPopulationHistoryRun_atomic (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    {plan executed : List NativeIntegerGraphAddChoice} {before final : NativeIntegerGraphPopulationContext} {failed : Bool}
    {events : List NativeAtomicByteEvent} {sourceEvents : List (SourceGraphSetEvent Int)} {costs : List SourceSetCallCost}
    (run : NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator plan before final failed events sourceEvents executed costs) :
    NativeAtomicByteRun before.allocations before.heap events final.allocations final.heap := by
  induction run with
  | done before => exact .done before.allocations before.heap
  | failed selected call => exact call.packet
  | next selected call tail ih => exact nativeAtomicByteRun_append call.packet ih

theorem nativeIntegerGraphPopulationHistoryRun_source (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    {plan executed : List NativeIntegerGraphAddChoice} {before final : NativeIntegerGraphPopulationContext} {failed : Bool}
    {events : List NativeAtomicByteEvent} {sourceEvents : List (SourceGraphSetEvent Int)} {costs : List SourceSetCallCost}
    (run : NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator plan before final failed events sourceEvents executed costs)
    (objectValue : Nat → Int) :
    (∀ pointer, pool pointer → objectValue pointer = nativeLongDecodedValue before.heap pointer) →
    SourceGraphSetRun 16 pythonLongHash nativeSetHashWord64 objectValue sourceEvents before.graph final.graph failed := by
  induction run with
  | done before => intro agreement; exact .done before.graph
  | failed selected call =>
    intro agreement
    exact .error (sourceGraphSetStep_call_value_transport _ objectValue call.source (agreement _ selected))
  | @next choice rest before middle final branch firstEvents events cost failed sourceEvents executed costs selected call tail ih =>
    intro agreement
    have first := sourceGraphSetStep_call_value_transport _ objectValue call.source (agreement choice.query selected)
    have ok : sourceSetMethodFailed true (some branch) = false := by cases branch <;> rfl
    rw [ok] at first
    exact .next first (ih (fun pointer present => (agreement pointer present).trans (call.values pointer present).symm))

theorem nativeIntegerGraphPopulationHistoryRun_current (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    {plan executed : List NativeIntegerGraphAddChoice} {before final : NativeIntegerGraphPopulationContext} {failed : Bool}
    {events : List NativeAtomicByteEvent} {sourceEvents : List (SourceGraphSetEvent Int)} {costs : List SourceSetCallCost}
    (run : NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator plan before final failed events sourceEvents executed costs) :
    NativeIntegerGraphPopulationCurrent scratch longHashSymbol pool objects roots before → NativeIntegerGraphPopulationCurrent scratch longHashSymbol pool objects roots final := by
  induction run with
  | done before => exact id
  | failed selected call => intro initial; exact call.current
  | next selected call tail ih => intro initial; exact ih call.current

theorem nativeIntegerGraphPopulationHistoryRun_normal (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    {plan executed : List NativeIntegerGraphAddChoice} {before final : NativeIntegerGraphPopulationContext} {failed : Bool}
    {events : List NativeAtomicByteEvent} {sourceEvents : List (SourceGraphSetEvent Int)} {costs : List SourceSetCallCost}
    (run : NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator plan before final failed events sourceEvents executed costs) :
    NativeIntegerGraphPopulationReady scratch longHashSymbol pool objects roots before → failed = false →
      NativeIntegerGraphPopulationReady scratch longHashSymbol pool objects roots final := by
  induction run with
  | done before => intro initial returned; exact initial
  | failed selected call => intro initial impossible; cases impossible
  | @next choice rest before middle final branch firstEvents events cost failed sourceEvents executed costs selected call tail ih =>
    intro initial returned
    exact ih (call.normal branch rfl) returned

theorem nativeIntegerGraphPopulationHistoryRun_values (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    {plan executed : List NativeIntegerGraphAddChoice} {before final : NativeIntegerGraphPopulationContext} {failed : Bool}
    {events : List NativeAtomicByteEvent} {sourceEvents : List (SourceGraphSetEvent Int)} {costs : List SourceSetCallCost}
    (run : NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator plan before final failed events sourceEvents executed costs) :
    ∀ pointer, pool pointer → nativeLongDecodedValue final.heap pointer = nativeLongDecodedValue before.heap pointer := by
  induction run with
  | done before => intro pointer present; rfl
  | failed selected call => exact call.values
  | next selected call tail ih => intro pointer present; exact (ih pointer present).trans (call.values pointer present)

theorem nativeIntegerGraphPopulationHistoryRun_refs (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    {plan executed : List NativeIntegerGraphAddChoice} {before final : NativeIntegerGraphPopulationContext} {failed : Bool}
    {events : List NativeAtomicByteEvent} {sourceEvents : List (SourceGraphSetEvent Int)} {costs : List SourceSetCallCost}
    (run : NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator plan before final failed events sourceEvents executed costs) :
    final.graph.refs = before.graph.refs := by
  induction run with
  | done before => rfl
  | failed selected call => exact call.refs
  | next selected call tail ih => exact ih.trans call.refs

theorem nativeIntegerGraphPopulationHistoryRun_prefix (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    {plan executed : List NativeIntegerGraphAddChoice} {before final : NativeIntegerGraphPopulationContext} {failed : Bool}
    {events : List NativeAtomicByteEvent} {sourceEvents : List (SourceGraphSetEvent Int)} {costs : List SourceSetCallCost}
    (run : NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator plan before final failed events sourceEvents executed costs) :
    executed.IsPrefix plan ∧ sourceEvents.filterMap nativeIntegerGraphEventChoice = executed ∧ costs.length = executed.length := by
  induction run with
  | done before => exact ⟨⟨[], rfl⟩, rfl, rfl⟩
  | @failed choice rest before after events cost selected call => exact ⟨⟨rest, rfl⟩, rfl, rfl⟩
  | next selected call tail ih =>
    obtain ⟨unused, prefixEvidence⟩ := ih.1
    exact ⟨⟨unused, by simpa only [List.cons_append] using congrArg (List.cons _) prefixEvidence⟩,
      by simpa only [List.filterMap_cons, nativeIntegerGraphEventChoice, nativeIntegerGraphPopulationRequest, Option.map_some, Option.some.injEq] using congrArg (List.cons _) ih.2.1,
      by simpa only [List.length_cons] using congrArg Nat.succ ih.2.2⟩

theorem nativeIntegerGraphPopulationHistoryRun_complete (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    {plan executed : List NativeIntegerGraphAddChoice} {before final : NativeIntegerGraphPopulationContext} {failed : Bool}
    {events : List NativeAtomicByteEvent} {sourceEvents : List (SourceGraphSetEvent Int)} {costs : List SourceSetCallCost}
    (run : NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator plan before final failed events sourceEvents executed costs) :
    failed = false → executed = plan := by
  induction run with
  | done before => intro returned; rfl
  | failed selected call => intro impossible; cases impossible
  | next selected call tail ih => intro returned; exact congrArg (List.cons _) (ih returned)

theorem nativeIntegerGraphPopulationHistoryRun_exists (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (allocator : List NativeWordBuffer → Nat → Option Nat)
    (provenance : ∀ allocations, NativeWordAllocationsValid allocations → NativeSetMallocProvenance allocations (allocator allocations))
    (plan : List NativeIntegerGraphAddChoice) :
    ∀ before, NativeIntegerGraphPopulationReady scratch longHashSymbol pool objects roots before →
    (∀ choice, choice ∈ plan → pool choice.query ∧ ∃ object, before.graph.refs choice.role choice.node = some object) →
    ∃ final failed events sourceEvents executed costs,
      NativeIntegerGraphPopulationHistoryRun scratch longHashSymbol pool objects roots allocator plan before final failed events sourceEvents executed costs := by
  induction plan with
  | nil => intro before ready registered; exact ⟨before, false, [], [], [], [], .done before⟩
  | cons choice rest ih =>
    intro before ready registered
    have selected := (registered choice List.mem_cons_self).1
    obtain ⟨object, reference⟩ := (registered choice List.mem_cons_self).2
    obtain ⟨outcome, middle, firstEvents, cost, call⟩ := nativeIntegerGraphPopulationCallRun_exists scratch longHashSymbol pool objects roots allocator before ready choice
      selected object reference (provenance before.allocations ready.current.allocationsValid)
    cases outcome with
    | none => exact ⟨middle, true, firstEvents, _, [choice], [cost], .failed selected call⟩
    | some branch =>
      have tailRegistered : ∀ other, other ∈ rest → pool other.query ∧ ∃ object, middle.graph.refs other.role other.node = some object := by
        intro other member
        have original := registered other (List.mem_cons_of_mem choice member)
        rw [call.refs]
        exact original
      obtain ⟨final, failed, events, sourceEvents, executed, costs, tail⟩ := ih middle (call.normal branch rfl) tailRegistered
      exact ⟨final, failed, firstEvents ++ events, _, choice :: executed, cost :: costs, .next selected call tail⟩

end LNF.Reducible
