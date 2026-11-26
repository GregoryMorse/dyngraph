module

public import LNF.Reducible.SourceGraphPredRowIterator

public section

/-! Literal outer dictionary next and inner set-next/add chronology. A failed
row returns before another vertex or table is scanned. Outgoing field/table
frames follow from the SAME calls, not a supplied frozen-output certificate.
The dictionary order is ordinary physical API input; native dictionary-slot,
heap/refcount/iterator/hash/vendor/interpreter costs remain separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem sourceGraphSetRun_append (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {events more : List (SourceGraphSetEvent V)} {state middle result : SourceGraphSetState V} {failed : Bool}
    (first : SourceGraphSetRun elementBytes hash hashWord objectValue events state middle false)
    (second : SourceGraphSetRun elementBytes hash hashWord objectValue more middle result failed) :
    SourceGraphSetRun elementBytes hash hashWord objectValue (events ++ more) state result failed := by
  induction events generalizing state with
  | nil => cases first with | done => exact second
  | cons event rest ih => cases first with | next step tail => exact .next step (ih tail)

theorem sourceGraphSetRun_error_append (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {events : List (SourceGraphSetEvent V)} {state result : SourceGraphSetState V}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue events state result true) (unused : List (SourceGraphSetEvent V)) :
    SourceGraphSetRun elementBytes hash hashWord objectValue (events ++ unused) state result true := by
  induction events generalizing state with
  | nil => cases run
  | cons event rest ih =>
    cases run with
    | next step tail => exact .next step (ih tail)
    | error step => exact .error step

omit [DecidableEq V] in
theorem sourceGraphOutgoingTables_frame (before after : SourceGraphSetState V)
    (records : ∀ node, sourceGraphSetObservedRecord after true node = sourceGraphSetObservedRecord before true node) (node : V) :
    sourceGraphOutgoingTables after node = sourceGraphOutgoingTables before node := by
  unfold sourceGraphOutgoingTables
  rw [records node]

omit [DecidableEq V] in
theorem sourceGraphSuccEdges_frame (vertices : List V) (before after : SourceGraphSetState V)
    (records : ∀ node, sourceGraphSetObservedRecord after true node = sourceGraphSetObservedRecord before true node) :
    sourceGraphSuccEdges vertices after = sourceGraphSuccEdges vertices before := by
  apply congrArg (List.flatMap · vertices)
  funext node
  rw [← sourceGraphSetObservedRecord_keys after true node, records node, sourceGraphSetObservedRecord_keys before true node]

inductive SourceGraphPredNestedRun (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (identity : V → Nat) (malloc : V → V → Nat → Option Nat) :
    List V → SourceGraphSetState V → List (SourceGraphSetEvent V) → SourceGraphSetState V → Bool → Nat → Nat → Nat → Prop where
  | done (state : SourceGraphSetState V) : SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc [] state [] state false 0 0 1
  | next {source : V} {rest : List V} {state middle result : SourceGraphSetState V}
      {rowEvents events : List (SourceGraphSetEvent V)} {failed : Bool} {rowSlots rowCalls slots calls dictionaryCalls : Nat} :
      SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc (sourceGraphOutgoingTables state source) state rowEvents middle false rowSlots rowCalls →
      SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc rest middle events result failed slots calls dictionaryCalls →
      SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc (source :: rest) state (rowEvents ++ events) result failed
        (rowSlots + slots) (rowCalls + calls) (dictionaryCalls + 1)
  | error {source : V} {rest : List V} {state result : SourceGraphSetState V}
      {events : List (SourceGraphSetEvent V)} {slots calls : Nat} :
      SourceGraphPredRowRun elementBytes hash hashWord objectValue source identity malloc (sourceGraphOutgoingTables state source) state events result true slots calls →
      SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc (source :: rest) state events result true slots calls 1

theorem sourceGraphPredNestedRun_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (word : ∀ cached, hashWord cached < 2 ^ 64) (objectValue : Nat → V)
    (identity : V → Nat) (objects : ∀ node, objectValue (identity node) = node) (malloc : V → V → Nat → Option Nat)
    (vertices : List V) (state : SourceGraphSetState V) (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (ready : SourceGraphSetStateReady state)
    (registered : ∀ source target, source ∈ vertices → target ∈ sourceGraphSetKeys state true source → ∃ receiver, state.refs false target = some receiver) :
    ∃ events result failed slots calls dictionaryCalls, SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc vertices state events result failed slots calls dictionaryCalls := by
  induction vertices generalizing state with
  | nil => exact ⟨[], state, false, 0, 0, 1, .done state⟩
  | cons source rest ih =>
    have rowRegistered : ∀ target, target ∈ pythonSetKeys (sourceGraphOutgoingTables state source) → ∃ receiver, state.refs false target = some receiver := by
      intro target included
      rw [sourceGraphOutgoingTables_keys] at included
      exact registered source target List.mem_cons_self included
    obtain ⟨rowEvents, middle, rowFailed, rowSlots, rowCalls, row⟩ := sourceGraphPredRowRun_exists elementBytes pointerBytes hash hashWord word objectValue source identity (objects source) malloc
      (sourceGraphOutgoingTables state source) state valid ready rowRegistered
    cases rowFailed with
    | true => exact ⟨_, middle, true, rowSlots, rowCalls, 1, .error row⟩
    | false =>
      have middleValid := sourceGraphPredRowRun_valid _ pointerBytes _ _ _ _ _ _ row valid
      have middleReady := sourceGraphPredRowRun_ready _ _ _ _ _ _ _ row ready
      have frames := sourceGraphPredRowRun_outgoing_records _ pointerBytes _ _ _ _ _ _ row valid
      have middleRegistered : ∀ later target, later ∈ rest → target ∈ sourceGraphSetKeys middle true later → ∃ id, middle.refs false target = some id := by
        intro later target laterIn targetIn
        rw [← sourceGraphSetObservedRecord_keys middle true later, frames later, sourceGraphSetObservedRecord_keys state true later] at targetIn
        obtain ⟨id, reference⟩ := registered later target (List.mem_cons_of_mem source laterIn) targetIn
        exact ⟨id, by rw [sourceGraphPredRowRun_refs _ _ _ _ _ _ _ row]; exact reference⟩
      obtain ⟨events, result, failed, slots, calls, dictionaryCalls, tail⟩ := ih middle middleValid middleReady middleRegistered
      exact ⟨_, result, failed, _, _, _, .next row tail⟩

theorem sourceGraphPredNestedRun_project (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {vertices : List V} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc vertices state events result failed slots calls dictionaryCalls) :
    SourceGraphSetStateValid elementBytes hash hashWord objectValue state →
    SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphPredAddEvents (sourceGraphSuccEdges vertices state) identity malloc) state result failed := by
  induction run with
  | done state => intro _; exact .done state
  | @next source rest state middle result rowEvents events failed rowSlots rowCalls slots calls dictionaryCalls row tail ih =>
    intro valid
    have rowProjected := sourceGraphPredRowRun_project _ _ _ _ _ _ _ row
    rw [sourceGraphOutgoingTables_keys] at rowProjected
    have frames := sourceGraphPredRowRun_outgoing_records _ pointerBytes _ _ _ _ _ _ row valid
    have tailProjected := ih (sourceGraphPredRowRun_valid _ pointerBytes _ _ _ _ _ _ row valid)
    rw [sourceGraphSuccEdges_frame rest state middle frames] at tailProjected
    have joined := sourceGraphSetRun_append _ _ _ _ rowProjected tailProjected
    simpa only [sourceGraphSuccEdges, List.flatMap_cons, sourceGraphPredAddEvents, sourceGraphPredRowEvents,
      List.map_append, List.map_map, Function.comp_def] using joined
  | @error source rest state result events slots calls row =>
    intro valid
    have rowProjected := sourceGraphPredRowRun_project _ _ _ _ _ _ _ row
    rw [sourceGraphOutgoingTables_keys] at rowProjected
    have extended := sourceGraphSetRun_error_append _ _ _ _ rowProjected (sourceGraphPredAddEvents (sourceGraphSuccEdges rest state) identity malloc)
    simpa only [sourceGraphSuccEdges, List.flatMap_cons, sourceGraphPredAddEvents, sourceGraphPredRowEvents,
      List.map_append, List.map_map, Function.comp_def] using extended

theorem sourceGraphPredNestedRun_outgoing_records (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {vertices : List V} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc vertices state events result failed slots calls dictionaryCalls)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (node : V) :
    sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord state true node :=
  sourceGraphPredAddRun_outgoing_records _ pointerBytes _ _ _ _ _ _ (sourceGraphPredNestedRun_project _ pointerBytes _ _ _ _ _ run valid) valid node

theorem sourceGraphPredNestedRun_dictionary_positive (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {vertices : List V} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc vertices state events result failed slots calls dictionaryCalls) : 1 ≤ dictionaryCalls := by
  cases run <;> omega

theorem sourceGraphPredNestedRun_dictionary_bound (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {vertices : List V} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc vertices state events result failed slots calls dictionaryCalls) : dictionaryCalls ≤ vertices.length + 1 := by
  induction run with
  | done => change 1 ≤ 1; decide
  | next row tail ih => simpa only [List.length_cons, Nat.add_assoc] using Nat.add_le_add_right ih 1
  | error => simp

theorem sourceGraphPredNestedRun_set_calls (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {vertices : List V} {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc vertices state events result failed slots calls dictionaryCalls) :
    calls = events.length + (dictionaryCalls - 1) := by
  induction run with
  | done => rfl
  | next row tail ih =>
    have rowCount := sourceGraphPredRowRun_calls _ _ _ _ _ _ _ row
    have positive := sourceGraphPredNestedRun_dictionary_positive _ _ _ _ _ _ tail
    simp only [List.length_append]
    simp only [ite_false, Bool.false_eq_true] at rowCount
    omega
  | error row => simpa using sourceGraphPredRowRun_calls _ _ _ _ _ _ _ row

end LNF.Reducible
