module

public import LNF.Reducible.SourceNativeGraphIteratorStartPost
import LNF.Reducible.SourceGraphPredRowIterator
import LNF.Reducible.SourceNativeGraphNextFrame
import LNF.Reducible.SourceNativeGraphPredConstructor

public section

/-! Normal membership follows the SAME actual field-row pred adds. Iterator
allocation is source-state neutral; no complete transpose is assumed. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGraphIteratorRowRun_membership (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    failed = false → SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph → ∀ node key,
      key ∈ sourceGraphSetKeys result false node ↔ key ∈ sourceGraphSetKeys graph false node ∨
        (key, node) ∈ (pythonSetKeys (entries.map sourceSetProbeSlot)).map (fun target => (source, target)) := by
  induction run with
  | done entries fields registry graph afterHeap resultFields reads found scan =>
    intro ok valid node key
    have keys := (pythonSetNextScan_partition (entries.map sourceSetProbeSlot)).2
    rw [found, (pythonSetNextScan_none _ found).1] at keys
    simp only [Option.toList_none, pythonSetKeys, List.filterMap_nil, List.nil_append] at keys
    change pythonSetKeys (entries.map sourceSetProbeSlot) = [] at keys
    rw [keys]; simp
  | error => intro impossible; cases impossible
  | @next entries fields nextFields resultFields target registry middle after graph nextGraph result afterHeap event events failed reads more inspected cost costs found scan step tail ih =>
    intro ok valid node key
    have nextValid := sourceGraphSetStep_valid 16 (by omega) hash nativeSetHashWord64 objectValue (nativeGraphCallStep_source dummy objectValue scratch hash step) valid
    rw [ih ok nextValid node key,
      nativeGraphPredCallStep_membership dummy objectValue scratch hash source target identity (malloc target) step rfl valid node key,
      sourceGraphSetNext_keys (entries.map sourceSetProbeSlot) target found, nativeSetNextScan_remaining_drop]
    simp only [List.map_cons, List.mem_cons, Prod.mk.injEq, or_assoc, or_left_comm]

theorem nativeGraphIteratorRowStart_membership (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {fields : Option NativeSetIteratorFields} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowStart dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph answer events after result fields failed inspected reads costs)
    (ok : failed = false) (valid : SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph)
    (actual : sourceGraphOutgoingTables graph source = state.array.entries.map sourceSetProbeSlot) (node key : V) :
    key ∈ sourceGraphSetKeys result false node ↔ key ∈ sourceGraphSetKeys graph false node ∨
      (key, node) ∈ (sourceGraphSetKeys graph true source).map (fun target => (source, target)) := by
  cases run with
  | error => cases ok
  | created creation row =>
    have keys : pythonSetKeys (state.array.entries.map sourceSetProbeSlot) = sourceGraphSetKeys graph true source := by rw [← actual, sourceGraphOutgoingTables_keys]
    have result := nativeGraphIteratorRowRun_membership dummy objectValue scratch hash source identity malloc _ object table state row ok valid node key
    simpa only [keys] using result

end LNF.Reducible
