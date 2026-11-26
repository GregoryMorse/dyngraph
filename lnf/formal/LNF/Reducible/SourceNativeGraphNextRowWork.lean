module

public import LNF.Reducible.SourceNativeGraphNextRow
import LNF.Reducible.SourceGraphPredRowIterator
public import LNF.Reducible.SourceGraphSuccToPred

public section

/-! Construct native row scans from actual graph references and current fields,
then derive SAME call projection, normal readiness and all-outcome read charges.
The source expression counts are separate from compiler and machine costs. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGraphNextRowStart_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (source : V) (identity : Nat)
    (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (registry : NativeSetRegistry V) (graph : SourceGraphSetState V)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) (outgoing : Nat) (reference : graph.refs true source = some outgoing)
    (valid : ∀ target, target ∈ sourceGraphSetKeys graph true source → NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity, malloc target⟩)
    (registered : ∀ target, target ∈ sourceGraphSetKeys graph true source → ∃ object, graph.refs false target = some object) :
    ∃ table state events after result failed inspected calls reads costs,
      registry.records outgoing = some (table, state) ∧
      sourceGraphOutgoingTables graph source = state.array.entries.map sourceSetProbeSlot ∧
      NativeGraphNextRowRun dummy objectValue scratch hash source identity malloc outgoing table state state.array.entries 0 registry graph
        events after result failed inspected calls reads costs := by
  obtain ⟨record, found⟩ := ready.graphValid.2.1 true source outgoing reference
  obtain ⟨state, completed⟩ := ready.graphReady outgoing record found
  obtain ⟨table, represented⟩ := ready.binding outgoing record found
  have present : registry.records outgoing = some (table, state) := by simpa only [completed, sourceSetStoredReturned] using represented
  have receiver := ready.receivers.fields outgoing table state present
  have keys : pythonSetKeys (state.array.entries.map sourceSetProbeSlot) = sourceGraphSetKeys graph true source := by
    rw [sourceGraphSetKeys_receiver graph true source outgoing record reference found, completed]
    rfl
  have actual : sourceGraphOutgoingTables graph source = state.array.entries.map sourceSetProbeSlot := by
    simp only [sourceGraphOutgoingTables, sourceGraphSetObservedRecord, reference, Option.bind_some, found, Option.getD_some, completed, sourceSetStoredReturned]
  obtain ⟨events, after, result, failed, inspected, calls, reads, costs, run⟩ := nativeGraphNextRowRun_exists dummy dummyPositive dummyBound objectValue scratch hash source identity malloc outgoing table state
    state.array.entries 0 registry graph ready reference present (by omega)
    (nativeSetTableWords_key_suffix registry.heap ready.heap dummy objectValue table state.array.entries receiver.represented.2.2.2.2.1)
    (fun target member => valid target (by rw [← keys]; exact member))
    (fun target member => registered target (by rw [← keys]; exact member))
  exact ⟨table, state, events, after, result, failed, inspected, calls, reads, costs, present, actual, run⟩

theorem nativeGraphNextRowRun_project (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (outgoing table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {position : Nat} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphNextRowRun dummy objectValue scratch hash source identity malloc outgoing table state entries position registry graph events after result failed inspected calls reads costs) :
    NativeGraphCallRun dummy objectValue scratch hash (nativeGraphNextRowRequests source identity malloc (pythonSetKeys (entries.map sourceSetProbeSlot))) registry graph events after result failed costs := by
  induction run with
  | done entries position registry graph reads found scan =>
    have keys := (pythonSetNextScan_partition (entries.map sourceSetProbeSlot)).2
    rw [found, (pythonSetNextScan_none _ found).1] at keys
    simp only [Option.toList_none, pythonSetKeys, List.filterMap_nil, List.nil_append] at keys
    change pythonSetKeys (entries.map sourceSetProbeSlot) = [] at keys
    rw [keys]
    exact .done registry graph
  | @next entries position target registry middle after graph next result event events failed reads more inspected calls cost costs found scan step tail ih =>
    rw [sourceGraphSetNext_keys (entries.map sourceSetProbeSlot) target found, nativeSetNextScan_remaining_drop]
    exact .next step ih
  | @error entries position target registry after graph result event reads cost found scan step =>
    rw [sourceGraphSetNext_keys (entries.map sourceSetProbeSlot) target found, nativeSetNextScan_remaining_drop]
    exact .error step

theorem nativeGraphNextRowRun_normal_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (outgoing table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {position : Nat} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphNextRowRun dummy objectValue scratch hash source identity malloc outgoing table state entries position registry graph events after result failed inspected calls reads costs) :
    failed = false → NativeGraphClientReady dummy objectValue scratch hash registry graph → NativeGraphClientReady dummy objectValue scratch hash after result := by
  induction run with
  | done => intro ok ready; exact ready
  | error => intro impossible; cases impossible
  | next found scan step tail ih => intro ok ready; exact ih ok (nativeGraphCallStep_client_ready dummy objectValue scratch hash step rfl ready)

theorem nativeGraphNextRowRun_outgoing (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (outgoing table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {position : Nat} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphNextRowRun dummy objectValue scratch hash source identity malloc outgoing table state entries position registry graph events after result failed inspected calls reads costs)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) (node : V) :
    sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord graph true node := by
  have projected := nativeGraphNextRowRun_project dummy objectValue scratch hash source identity malloc outgoing table state run
  have same : nativeGraphPredCallRequests ((pythonSetKeys (entries.map sourceSetProbeSlot)).map fun target => (source, target)) (fun _ => identity) (fun _ target => malloc target) =
      nativeGraphNextRowRequests source identity malloc (pythonSetKeys (entries.map sourceSetProbeSlot)) := by
    simp [nativeGraphPredCallRequests, nativeGraphNextRowRequests, List.map_map]
  rw [← same] at projected
  exact nativeGraphPredCallRun_outgoing dummy objectValue scratch hash _ _ _ projected ready.receivers ready.binding ready.graphValid node

theorem nativeGraphNextRowRun_counts (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (outgoing table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {position : Nat} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphNextRowRun dummy objectValue scratch hash source identity malloc outgoing table state entries position registry graph events after result failed inspected calls reads costs) :
    reads.length = calls ∧ events.length = costs.length ∧ calls = events.length + (if failed then 0 else 1) := by
  induction run with
  | done | error => exact ⟨rfl, rfl, rfl⟩
  | next found scan step tail ih => simp only [List.length_cons]; exact ⟨by omega, by omega, by omega⟩

theorem nativeGraphNextRowRun_inspected (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (outgoing table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {position : Nat} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphNextRowRun dummy objectValue scratch hash source identity malloc outgoing table state entries position registry graph events after result failed inspected calls reads costs) : inspected ≤ entries.length := by
  induction run with
  | done entries position registry graph reads found scan => simpa only [List.length_map] using pythonSetNextScan_work (entries.map sourceSetProbeSlot)
  | @error entries position target registry after graph result event reads cost found scan step =>
    simpa only [List.length_map] using pythonSetNextScan_work (entries.map sourceSetProbeSlot)
  | @next entries position target registry middle after graph next result event events failed reads more inspected calls cost costs found scan step tail ih =>
    have partition := (pythonSetNextScan_partition (entries.map sourceSetProbeSlot)).1
    rw [nativeSetNextScan_remaining_drop] at partition
    simp only [List.length_map] at partition
    omega

theorem nativeGraphNextRowRun_key_reads (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (outgoing table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {position : Nat} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphNextRowRun dummy objectValue scratch hash source identity malloc outgoing table state entries position registry graph events after result failed inspected calls reads costs) :
    (reads.map List.length).sum ≤ 3 * inspected := by
  induction run with
  | done entries position registry graph reads found scan =>
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using (nativeSetNextKeyLoop_read_count _ _ dummy objectValue _ _ scan.2).2
  | error found scan step =>
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using (nativeSetNextKeyLoop_read_count _ _ dummy objectValue _ _ scan.2).2
  | next found scan step tail ih =>
    have first := (nativeSetNextKeyLoop_read_count _ _ dummy objectValue _ _ scan.2).2
    simp only [List.map_cons, List.sum_cons]
    omega

end LNF.Reducible
