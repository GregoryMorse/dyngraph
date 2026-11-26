module

public import LNF.Reducible.SourceGraphPredNestedIterator

public section

/-! SAME nested constructor's exact executed prefix and set-next/slot charges,
including the first failed add. Bounds follow from actual scan partitions,
source receiver frames and finite dictionary order, not a desired budget or
accepted constructor output. These count decoded scans and API next calls;
native heap/dictionary/hash/allocator/refcount/interpreter costs remain open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def sourceGraphOutgoingCapacitySum (vertices : List V) (state : SourceGraphSetState V) : Nat :=
  vertexWeightSum (fun node => (sourceGraphOutgoingTables state node).length) vertices

omit [DecidableEq V] in
theorem sourceGraphOutgoingCapacitySum_frame (vertices : List V) (before after : SourceGraphSetState V)
    (records : ∀ node, sourceGraphSetObservedRecord after true node = sourceGraphSetObservedRecord before true node) :
    sourceGraphOutgoingCapacitySum vertices after = sourceGraphOutgoingCapacitySum vertices before := by
  apply congrArg (vertexWeightSum · vertices)
  funext node
  rw [sourceGraphOutgoingTables_frame before after records node]

theorem sourceGraphPredNestedRun_prefix (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {vertices : List V} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc vertices state events result failed slots calls dictionaryCalls) :
    SourceGraphSetStateValid elementBytes hash hashWord objectValue state →
    ∃ unused, events ++ unused = sourceGraphPredAddEvents (sourceGraphSuccEdges vertices state) identity malloc := by
  induction run with
  | done state => intro _; exact ⟨[], rfl⟩
  | @next source rest state middle result rowEvents events failed rowSlots rowCalls slots calls dictionaryCalls row tail ih =>
    intro valid
    have rowComplete := (sourceGraphPredRowRun_normal_scan _ _ _ _ _ _ _ row rfl).2
    rw [sourceGraphOutgoingTables_keys] at rowComplete
    have frames := sourceGraphPredRowRun_outgoing_records _ pointerBytes _ _ _ _ _ _ row valid
    obtain ⟨unused, same⟩ := ih (sourceGraphPredRowRun_valid _ pointerBytes _ _ _ _ _ _ row valid)
    rw [sourceGraphSuccEdges_frame rest state middle frames] at same
    refine ⟨unused, ?_⟩
    rw [List.append_assoc, rowComplete]
    simpa only [sourceGraphSuccEdges, List.flatMap_cons, sourceGraphPredAddEvents, sourceGraphPredRowEvents,
      List.map_append, List.map_map, Function.comp_def] using congrArg (fun tailEvents => sourceGraphPredRowEvents source (sourceGraphSetKeys state true source) identity malloc ++ tailEvents) same
  | @error source rest state result events slots calls row =>
    intro valid
    obtain ⟨unused, same⟩ := sourceGraphPredRowRun_prefix _ _ _ _ _ _ _ row
    rw [sourceGraphOutgoingTables_keys] at same
    refine ⟨unused ++ sourceGraphPredAddEvents (sourceGraphSuccEdges rest state) identity malloc, ?_⟩
    simpa only [List.append_assoc, sourceGraphSuccEdges, List.flatMap_cons, sourceGraphPredAddEvents, sourceGraphPredRowEvents,
      List.map_append, List.map_map, Function.comp_def] using congrArg (fun prefixEvents => prefixEvents ++ sourceGraphPredAddEvents (sourceGraphSuccEdges rest state) identity malloc) same

theorem sourceGraphPredNestedRun_events_bound (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {vertices : List V} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc vertices state events result failed slots calls dictionaryCalls)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) : events.length ≤ (sourceGraphSuccEdges vertices state).length := by
  obtain ⟨unused, same⟩ := sourceGraphPredNestedRun_prefix _ pointerBytes _ _ _ _ _ run valid
  have sizes := congrArg List.length same
  simp only [List.length_append, sourceGraphPredAddEvents, List.length_map] at sizes
  omega

theorem sourceGraphPredNestedRun_set_calls_bound (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {vertices : List V} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc vertices state events result failed slots calls dictionaryCalls)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) : calls ≤ (sourceGraphSuccEdges vertices state).length + vertices.length := by
  have count := sourceGraphPredNestedRun_set_calls _ _ _ _ _ _ run
  have eventsBound := sourceGraphPredNestedRun_events_bound _ pointerBytes _ _ _ _ _ run valid
  have dictionaryBound := sourceGraphPredNestedRun_dictionary_bound _ _ _ _ _ _ run
  omega

theorem sourceGraphPredNestedRun_slots_bound (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {vertices : List V} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc vertices state events result failed slots calls dictionaryCalls) :
    SourceGraphSetStateValid elementBytes hash hashWord objectValue state → slots ≤ sourceGraphOutgoingCapacitySum vertices state := by
  induction run with
  | done state => intro _; exact Nat.le_refl 0
  | @next source rest state middle result rowEvents events failed rowSlots rowCalls slots calls dictionaryCalls row tail ih =>
    intro valid
    have rowBound := sourceGraphPredRowRun_inspected _ _ _ _ _ _ _ row
    have frames := sourceGraphPredRowRun_outgoing_records _ pointerBytes _ _ _ _ _ _ row valid
    have tailBound := ih (sourceGraphPredRowRun_valid _ pointerBytes _ _ _ _ _ _ row valid)
    rw [sourceGraphOutgoingCapacitySum_frame rest state middle frames] at tailBound
    change rowSlots + slots ≤ (sourceGraphOutgoingTables state source).length + sourceGraphOutgoingCapacitySum rest state
    exact Nat.add_le_add rowBound tailBound
  | @error source rest state result events slots calls row =>
    intro _
    have bounded := sourceGraphPredRowRun_inspected _ _ _ _ _ _ _ row
    change slots ≤ (sourceGraphOutgoingTables state source).length + sourceGraphOutgoingCapacitySum rest state
    omega

theorem sourceGraphPredNestedRun_normal_events (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {vertices : List V} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc vertices state events result failed slots calls dictionaryCalls) :
    SourceGraphSetStateValid elementBytes hash hashWord objectValue state → failed = false → events = sourceGraphPredAddEvents (sourceGraphSuccEdges vertices state) identity malloc := by
  induction run with
  | done state => intro _ _; rfl
  | @next source rest state middle result rowEvents events failed rowSlots rowCalls slots calls dictionaryCalls row tail ih =>
    intro valid ok
    have rowComplete := (sourceGraphPredRowRun_normal_scan _ _ _ _ _ _ _ row rfl).2
    rw [sourceGraphOutgoingTables_keys] at rowComplete
    have frames := sourceGraphPredRowRun_outgoing_records _ pointerBytes _ _ _ _ _ _ row valid
    have tailComplete := ih (sourceGraphPredRowRun_valid _ pointerBytes _ _ _ _ _ _ row valid) ok
    rw [sourceGraphSuccEdges_frame rest state middle frames] at tailComplete
    rw [rowComplete, tailComplete]
    simp only [sourceGraphSuccEdges, List.flatMap_cons, sourceGraphPredAddEvents, sourceGraphPredRowEvents,
      List.map_append, List.map_map, Function.comp_def]
  | error row => intro _ impossible; cases impossible

theorem sourceGraphPredNestedRun_normal_totals (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {vertices : List V} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc vertices state events result failed slots calls dictionaryCalls) :
    SourceGraphSetStateValid elementBytes hash hashWord objectValue state → failed = false →
      slots = sourceGraphOutgoingCapacitySum vertices state ∧ dictionaryCalls = vertices.length + 1 := by
  induction run with
  | done state => intro _ _; exact ⟨rfl, rfl⟩
  | @next source rest state middle result rowEvents events failed rowSlots rowCalls slots calls dictionaryCalls row tail ih =>
    intro valid ok
    have rowComplete := (sourceGraphPredRowRun_normal_scan _ _ _ _ _ _ _ row rfl).1
    have frames := sourceGraphPredRowRun_outgoing_records _ pointerBytes _ _ _ _ _ _ row valid
    have tailComplete := ih (sourceGraphPredRowRun_valid _ pointerBytes _ _ _ _ _ _ row valid) ok
    rw [sourceGraphOutgoingCapacitySum_frame rest state middle frames] at tailComplete
    refine ⟨?_, ?_⟩
    · change rowSlots + slots = (sourceGraphOutgoingTables state source).length + sourceGraphOutgoingCapacitySum rest state
      rw [rowComplete, tailComplete.1]
    · simp only [List.length_cons]; omega
  | error row => intro _ impossible; cases impossible

theorem sourceGraphPredNestedRun_normal_set_calls (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {vertices : List V} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc vertices state events result false slots calls dictionaryCalls)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) : calls = (sourceGraphSuccEdges vertices state).length + vertices.length := by
  have count := sourceGraphPredNestedRun_set_calls _ _ _ _ _ _ run
  rw [sourceGraphPredNestedRun_normal_events _ pointerBytes _ _ _ _ _ run valid rfl] at count
  simp only [sourceGraphPredAddEvents, List.length_map] at count
  have totals := sourceGraphPredNestedRun_normal_totals _ pointerBytes _ _ _ _ _ run valid rfl
  omega

end LNF.Reducible
