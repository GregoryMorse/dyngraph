module

public import LNF.Reducible.SourceGraphSuccToPred

public section

/-! Actual repeated set-next scans interleaved with the SAME pred[y].add(x)
calls. A failed add stops before the next scan; the partial set write remains.
The suffix is the physical iterator cursor's table suffix, not runtime list
precomputation. Native iterator/object/heap/refcount/hash/vendor realization
remains outside the preceding decoded stable-table API boundary. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem sourceGraphSetNext_positive (table : List (PythonSetSlot V)) (target : V)
    (found : (pythonSetNextScan table).key = some target) : 0 < (pythonSetNextScan table).inspected := by
  cases table with
  | nil => cases found
  | cons slot rest => cases slot <;> simp only [pythonSetNextScan] <;> omega

omit [DecidableEq V] in
theorem sourceGraphSetNext_remaining_lt (table : List (PythonSetSlot V)) (target : V)
    (found : (pythonSetNextScan table).key = some target) : (pythonSetNextScan table).remaining.length < table.length := by
  have partition := (pythonSetNextScan_partition table).1
  have positive := sourceGraphSetNext_positive table target found
  omega

omit [DecidableEq V] in
theorem sourceGraphSetNext_keys (table : List (PythonSetSlot V)) (target : V)
    (found : (pythonSetNextScan table).key = some target) :
    pythonSetKeys table = target :: pythonSetKeys (pythonSetNextScan table).remaining := by
  have partition := (pythonSetNextScan_partition table).2
  simpa only [found, Option.toList_some, List.singleton_append] using partition

@[expose] def sourceGraphPredRowEvents (source : V) (targets : List V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat) : List (SourceGraphSetEvent V) :=
  targets.map fun target => .call false target ⟨true, source, identity source, malloc source target⟩

inductive SourceGraphPredRowRun (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (source : V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat) :
    List (PythonSetSlot V) → SourceGraphSetState V → List (SourceGraphSetEvent V) → SourceGraphSetState V → Bool → Nat → Nat → Prop where
  | done (table : List (PythonSetSlot V)) (state : SourceGraphSetState V) : (pythonSetNextScan table).key = none →
      SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc table state [] state false (pythonSetNextScan table).inspected 1
  | next {table : List (PythonSetSlot V)} {target : V} {state middle result : SourceGraphSetState V}
      {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat} :
      (pythonSetNextScan table).key = some target →
      SourceGraphSetStep elementBytes hash hashWord objectValue (.call false target ⟨true, source, identity source, malloc source target⟩) state middle false →
      SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc (pythonSetNextScan table).remaining middle events result failed inspected calls →
      SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc table state
        (.call false target ⟨true, source, identity source, malloc source target⟩ :: events) result failed
        ((pythonSetNextScan table).inspected + inspected) (calls + 1)
  | error {table : List (PythonSetSlot V)} {target : V} {state result : SourceGraphSetState V} :
      (pythonSetNextScan table).key = some target →
      SourceGraphSetStep elementBytes hash hashWord objectValue (.call false target ⟨true, source, identity source, malloc source target⟩) state result true →
      SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc table state
        [.call false target ⟨true, source, identity source, malloc source target⟩] result true (pythonSetNextScan table).inspected 1

theorem sourceGraphPredRowRun_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (word : ∀ cached, hashWord cached < 2 ^ 64) (objectValue : Nat → V)
    (source : V) (identity : V → Nat) (object : objectValue (identity source) = source) (malloc : V → V → Nat → Option Nat)
    (table : List (PythonSetSlot V)) (state : SourceGraphSetState V)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (ready : SourceGraphSetStateReady state)
    (registered : ∀ target, target ∈ pythonSetKeys table → ∃ receiver, state.refs false target = some receiver) :
    ∃ events result failed inspected calls, SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc table state events result failed inspected calls := by
  generalize sizeEq : table.length = size
  induction size using Nat.strongRecOn generalizing table state with
  | ind size ih =>
    cases found : (pythonSetNextScan table).key with
    | none => exact ⟨[], state, false, _, 1, .done table state found⟩
    | some target =>
      have keys := sourceGraphSetNext_keys table target found
      obtain ⟨receiver, reference⟩ := registered target (by rw [keys]; exact List.mem_cons_self)
      obtain ⟨middle, failed, step⟩ := sourceGraphSetStep_call_exists elementBytes pointerBytes hash hashWord word objectValue state valid ready false target receiver reference
        ⟨true, source, identity source, malloc source target⟩ object
      cases failed with
      | true => exact ⟨_, middle, true, _, 1, .error found step⟩
      | false =>
        have smaller : (pythonSetNextScan table).remaining.length < size := by rw [← sizeEq]; exact sourceGraphSetNext_remaining_lt table target found
        have middleValid := sourceGraphSetStep_valid _ pointerBytes _ _ _ step valid
        have middleReady := sourceGraphSetStep_ready _ _ _ _ step rfl ready
        have middleRegistered : ∀ later, later ∈ pythonSetKeys (pythonSetNextScan table).remaining → ∃ id, middle.refs false later = some id := by
          intro later included
          obtain ⟨id, ref⟩ := registered later (by rw [keys]; exact List.mem_cons_of_mem target included)
          exact ⟨id, by rw [sourceGraphSetStep_call_refs _ _ _ _ step]; exact ref⟩
        obtain ⟨events, result, lastFailed, inspected, calls, tail⟩ := ih _ smaller (pythonSetNextScan table).remaining middle middleValid middleReady middleRegistered rfl
        exact ⟨_, result, lastFailed, _, _, .next found step tail⟩

theorem sourceGraphPredRowRun_project (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (source : V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {table : List (PythonSetSlot V)} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat}
    (run : SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc table state events result failed inspected calls) :
    SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphPredRowEvents source (pythonSetKeys table) identity malloc) state result failed := by
  induction run with
  | done table state exhausted =>
    have keys := (pythonSetNextScan_partition table).2
    rw [exhausted, (pythonSetNextScan_none table exhausted).1] at keys
    simp only [Option.toList_none, pythonSetKeys, List.filterMap_nil, List.nil_append] at keys
    change pythonSetKeys table = [] at keys
    rw [keys]
    exact .done state
  | @next table target state middle result events failed inspected calls found step tail ih =>
    rw [sourceGraphSetNext_keys table target found]
    exact .next step ih
  | @error table target state result found step =>
    rw [sourceGraphSetNext_keys table target found]
    exact .error step

theorem sourceGraphPredRowRun_prefix (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (source : V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {table : List (PythonSetSlot V)} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat}
    (run : SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc table state events result failed inspected calls) :
    ∃ rest, events ++ rest = sourceGraphPredRowEvents source (pythonSetKeys table) identity malloc := by
  induction run with
  | done table state exhausted =>
    have keys := (pythonSetNextScan_partition table).2
    rw [exhausted, (pythonSetNextScan_none table exhausted).1] at keys
    simp only [Option.toList_none, pythonSetKeys, List.filterMap_nil, List.nil_append] at keys
    change pythonSetKeys table = [] at keys
    exact ⟨[], by rw [keys]; rfl⟩
  | @next table target state middle result events failed inspected calls found step tail ih =>
    obtain ⟨rest, same⟩ := ih
    exact ⟨rest, by rw [sourceGraphSetNext_keys table target found]; simpa only [sourceGraphPredRowEvents, List.map_cons, List.cons_append] using congrArg (List.cons _) same⟩
  | @error table target state result found step =>
    exact ⟨sourceGraphPredRowEvents source (pythonSetKeys (pythonSetNextScan table).remaining) identity malloc,
      by rw [sourceGraphSetNext_keys table target found]; rfl⟩

theorem sourceGraphPredRowRun_inspected (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (source : V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {table : List (PythonSetSlot V)} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat}
    (run : SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc table state events result failed inspected calls) : inspected ≤ table.length := by
  induction run with
  | done table state exhausted => exact pythonSetNextScan_work table
  | @next table target state middle result events failed inspected calls found step tail ih =>
    have partition := (pythonSetNextScan_partition table).1
    omega
  | error found step => exact pythonSetNextScan_work _

theorem sourceGraphPredRowRun_calls (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (source : V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {table : List (PythonSetSlot V)} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat}
    (run : SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc table state events result failed inspected calls) :
    calls = events.length + (if failed then 0 else 1) := by
  induction run with
  | done => rfl
  | next found step tail ih => simp only [List.length_cons]; omega
  | error => rfl

theorem sourceGraphPredRowRun_normal_scan (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (source : V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {table : List (PythonSetSlot V)} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat}
    (run : SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc table state events result failed inspected calls) :
    failed = false → inspected = table.length ∧ events = sourceGraphPredRowEvents source (pythonSetKeys table) identity malloc := by
  induction run with
  | done table state exhausted =>
    intro _
    have keys := (pythonSetNextScan_partition table).2
    rw [exhausted, (pythonSetNextScan_none table exhausted).1] at keys
    simp only [Option.toList_none, pythonSetKeys, List.filterMap_nil, List.nil_append] at keys
    change pythonSetKeys table = [] at keys
    exact ⟨(pythonSetNextScan_none table exhausted).2, by rw [keys]; rfl⟩
  | @next table target state middle result events failed inspected calls found step tail ih =>
    intro ok
    have complete := ih ok
    exact ⟨by have partition := (pythonSetNextScan_partition table).1; omega,
      by rw [sourceGraphSetNext_keys table target found]; exact congrArg (List.cons _) complete.2⟩
  | error => intro impossible; cases impossible

omit [DecidableEq V] in
theorem sourceGraphPredRowEvents_as_add (source : V) (targets : List V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat) :
    sourceGraphPredRowEvents source targets identity malloc = sourceGraphPredAddEvents (targets.map fun target => (source, target)) identity malloc := by
  simp [sourceGraphPredRowEvents, sourceGraphPredAddEvents, List.map_map]

theorem sourceGraphPredRowRun_valid (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (source : V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {table : List (PythonSetSlot V)} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat}
    (run : SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc table state events result failed inspected calls)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) : SourceGraphSetStateValid elementBytes hash hashWord objectValue result :=
  sourceGraphSetRun_valid _ pointerBytes _ _ _ (sourceGraphPredRowRun_project _ _ _ _ _ _ _ run) valid

theorem sourceGraphPredRowRun_ready (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (source : V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {table : List (PythonSetSlot V)} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {inspected calls : Nat}
    (run : SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc table state events result false inspected calls)
    (ready : SourceGraphSetStateReady state) : SourceGraphSetStateReady result :=
  sourceGraphSetRun_ready _ _ _ _ (sourceGraphPredRowRun_project _ _ _ _ _ _ _ run) rfl ready

theorem sourceGraphPredRowRun_refs (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (source : V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {table : List (PythonSetSlot V)} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat}
    (run : SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc table state events result failed inspected calls) : result.refs = state.refs := by
  have projected := sourceGraphPredRowRun_project _ _ _ _ _ _ _ run
  rw [sourceGraphPredRowEvents_as_add] at projected
  exact sourceGraphPredAddRun_refs _ _ _ _ _ _ _ projected

theorem sourceGraphPredRowRun_outgoing_records (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (source : V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {table : List (PythonSetSlot V)} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat}
    (run : SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc table state events result failed inspected calls)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (node : V) :
    sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord state true node := by
  have projected := sourceGraphPredRowRun_project _ _ _ _ _ _ _ run
  rw [sourceGraphPredRowEvents_as_add] at projected
  exact sourceGraphPredAddRun_outgoing_records _ pointerBytes _ _ _ _ _ _ projected valid node

theorem sourceGraphPredRowRun_events_length (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (source : V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {table : List (PythonSetSlot V)} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat}
    (run : SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc table state events result failed inspected calls) : events.length ≤ (pythonSetKeys table).length := by
  obtain ⟨rest, same⟩ := sourceGraphPredRowRun_prefix _ _ _ _ _ _ _ run
  have lengths := congrArg List.length same
  simp only [List.length_append, sourceGraphPredRowEvents, List.length_map] at lengths
  omega

theorem sourceGraphPredRowRun_calls_bound (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (source : V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {table : List (PythonSetSlot V)} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat}
    (run : SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc table state events result failed inspected calls) : calls ≤ (pythonSetKeys table).length + 1 := by
  have count := sourceGraphPredRowRun_calls _ _ _ _ _ _ _ run
  have bounded := sourceGraphPredRowRun_events_length _ _ _ _ _ _ _ run
  cases failed <;> simp only [ite_true, ite_false, Bool.false_eq_true] at count <;> omega

end LNF.Reducible
