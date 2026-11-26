module

public import LNF.Reducible.SourceNativeGraphNextRowWork
import LNF.Reducible.SourceGraphPredNestedIterator

public section

/-! Outer dictionary-next order composes literal native row scans and SAME
incoming adds. Each row begins from its actual current receiver; failed add
stops before another row. Dictionary iteration is still an API interface. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGraphCallStep_refs (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {request : NativeGraphCallRequest V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {event : SourceGraphSetEvent V} {failed : Bool} {cost : SourceSetCallCost}
    (step : NativeGraphCallStep dummy objectValue scratch hash request registry graph after result event failed cost) : result.refs = graph.refs := by
  cases step
  rfl

theorem nativeGraphNextRowRun_refs (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (outgoing table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {position : Nat} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphNextRowRun dummy objectValue scratch hash source identity malloc outgoing table state entries position registry graph events after result failed inspected calls reads costs) :
    result.refs = graph.refs := by
  induction run with
  | done => rfl
  | error found scan step => exact nativeGraphCallStep_refs dummy objectValue scratch hash step
  | next found scan step tail ih => exact ih.trans (nativeGraphCallStep_refs dummy objectValue scratch hash step)

inductive NativeGraphNextNestedRun (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat) :
    List V → NativeSetRegistry V → SourceGraphSetState V → List (SourceGraphSetEvent V) → NativeSetRegistry V → SourceGraphSetState V →
      Bool → Nat → Nat → List (List NativeOwnedMemoryEvent) → List SourceSetCallCost → Nat → Prop where
  | done (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) :
      NativeGraphNextNestedRun dummy objectValue scratch hash identity malloc [] registry graph [] registry graph false 0 0 [] [] 1
  | next {source : V} {rest : List V} {registry middle after : NativeSetRegistry V} {graph next result : SourceGraphSetState V}
      {outgoing table : Nat} {state : SourceSetStoredState V} {rowEvents events : List (SourceGraphSetEvent V)} {failed : Bool}
      {rowSlots rowCalls slots calls dictionaryCalls : Nat} {rowReads reads : List (List NativeOwnedMemoryEvent)} {rowCosts costs : List SourceSetCallCost} :
      graph.refs true source = some outgoing → registry.records outgoing = some (table, state) →
      sourceGraphOutgoingTables graph source = state.array.entries.map sourceSetProbeSlot →
      NativeGraphNextRowRun dummy objectValue scratch hash source (identity source) (malloc source) outgoing table state state.array.entries 0 registry graph rowEvents middle next false rowSlots rowCalls rowReads rowCosts →
      NativeGraphNextNestedRun dummy objectValue scratch hash identity malloc rest middle next events after result failed slots calls reads costs dictionaryCalls →
      NativeGraphNextNestedRun dummy objectValue scratch hash identity malloc (source :: rest) registry graph (rowEvents ++ events) after result failed
        (rowSlots + slots) (rowCalls + calls) (rowReads ++ reads) (rowCosts ++ costs) (dictionaryCalls + 1)
  | error {source : V} {rest : List V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
      {outgoing table : Nat} {state : SourceSetStoredState V} {events : List (SourceGraphSetEvent V)} {slots calls : Nat}
      {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} :
      graph.refs true source = some outgoing → registry.records outgoing = some (table, state) →
      sourceGraphOutgoingTables graph source = state.array.entries.map sourceSetProbeSlot →
      NativeGraphNextRowRun dummy objectValue scratch hash source (identity source) (malloc source) outgoing table state state.array.entries 0 registry graph events after result true slots calls reads costs →
      NativeGraphNextNestedRun dummy objectValue scratch hash identity malloc (source :: rest) registry graph events after result true slots calls reads costs 1

theorem nativeGraphNextNestedRun_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (identity : V → Nat)
    (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat) (vertices : List V)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (sources : ∀ source, source ∈ vertices → ∃ object, graph.refs true source = some object)
    (valid : ∀ source target, source ∈ vertices → target ∈ sourceGraphSetKeys graph true source →
      NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity source, malloc source target⟩)
    (registered : ∀ source target, source ∈ vertices → target ∈ sourceGraphSetKeys graph true source → ∃ object, graph.refs false target = some object) :
    ∃ events after result failed slots calls reads costs dictionaryCalls,
      NativeGraphNextNestedRun dummy objectValue scratch hash identity malloc vertices registry graph events after result failed slots calls reads costs dictionaryCalls := by
  induction vertices generalizing registry graph with
  | nil => exact ⟨[], registry, graph, false, 0, 0, [], [], 1, .done registry graph⟩
  | cons source rest ih =>
    obtain ⟨outgoing, reference⟩ := sources source List.mem_cons_self
    obtain ⟨table, state, rowEvents, middle, next, rowFailed, rowSlots, rowCalls, rowReads, rowCosts, present, actual, row⟩ :=
      nativeGraphNextRowStart_exists dummy dummyPositive dummyBound objectValue scratch hash source (identity source) (malloc source) registry graph ready outgoing reference
        (fun target member => valid source target List.mem_cons_self member) (fun target member => registered source target List.mem_cons_self member)
    cases rowFailed with
    | true => exact ⟨rowEvents, middle, next, true, rowSlots, rowCalls, rowReads, rowCosts, 1, .error reference present actual row⟩
    | false =>
      have nextReady := nativeGraphNextRowRun_normal_ready dummy objectValue scratch hash source (identity source) (malloc source) outgoing table state row rfl ready
      have refs := nativeGraphNextRowRun_refs dummy objectValue scratch hash source (identity source) (malloc source) outgoing table state row
      have frames := nativeGraphNextRowRun_outgoing dummy objectValue scratch hash source (identity source) (malloc source) outgoing table state row ready
      have keys : ∀ node, sourceGraphSetKeys next true node = sourceGraphSetKeys graph true node := by
        intro node
        rw [← sourceGraphSetObservedRecord_keys, frames node, sourceGraphSetObservedRecord_keys]
      have remainingSources : ∀ node, node ∈ rest → ∃ object, next.refs true node = some object := by
        intro node member
        rw [refs]
        exact sources node (List.mem_cons_of_mem source member)
      have remainingValid : ∀ node target, node ∈ rest → target ∈ sourceGraphSetKeys next true node →
          NativeSetReceiverRequestValid dummy objectValue hash ⟨true, node, identity node, malloc node target⟩ := by
        intro node target member included
        exact valid node target (List.mem_cons_of_mem source member) (by rw [← keys node]; exact included)
      have remainingRegistered : ∀ node target, node ∈ rest → target ∈ sourceGraphSetKeys next true node → ∃ object, next.refs false target = some object := by
        intro node target member included
        rw [refs]
        exact registered node target (List.mem_cons_of_mem source member) (by rw [← keys node]; exact included)
      obtain ⟨events, after, result, failed, slots, calls, reads, costs, dictionaryCalls, tail⟩ := ih middle next nextReady remainingSources remainingValid remainingRegistered
      exact ⟨rowEvents ++ events, after, result, failed, rowSlots + slots, rowCalls + calls, rowReads ++ reads, rowCosts ++ costs, dictionaryCalls + 1,
        .next reference present actual row tail⟩

theorem nativeGraphNextNestedRun_project (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    {vertices : List V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {dictionaryCalls : Nat}
    (run : NativeGraphNextNestedRun dummy objectValue scratch hash identity malloc vertices registry graph events after result failed slots calls reads costs dictionaryCalls) :
    NativeGraphClientReady dummy objectValue scratch hash registry graph → NativeGraphSetBinding after result ∧ NativeSetRegistrySeparated scratch after ∧
      SourceGraphSetRun 16 hash nativeSetHashWord64 objectValue events graph result failed ∧
      ∀ node, sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord graph true node := by
  induction run with
  | done => intro ready; exact ⟨ready.binding, ready.receivers.separated, .done _, fun _ => rfl⟩
  | error reference present actual row =>
    intro ready
    have projected := nativeGraphNextRowRun_project dummy objectValue scratch hash _ _ _ _ _ _ row
    obtain ⟨binding, separated, source⟩ := nativeGraphCallRun_projection dummy objectValue scratch hash projected ready.receivers ready.binding
    exact ⟨binding, separated, source, nativeGraphNextRowRun_outgoing dummy objectValue scratch hash _ _ _ _ _ _ row ready⟩
  | next reference present actual row tail ih =>
    intro ready
    have nextReady := nativeGraphNextRowRun_normal_ready dummy objectValue scratch hash _ _ _ _ _ _ row rfl ready
    obtain ⟨binding, separated, rest, finalFrames⟩ := ih nextReady
    have projected := nativeGraphNextRowRun_project dummy objectValue scratch hash _ _ _ _ _ _ row
    have first := (nativeGraphCallRun_projection dummy objectValue scratch hash projected ready.receivers ready.binding).2.2
    have frames := nativeGraphNextRowRun_outgoing dummy objectValue scratch hash _ _ _ _ _ _ row ready
    exact ⟨binding, separated, sourceGraphSetRun_append 16 hash nativeSetHashWord64 objectValue first rest,
      fun node => (finalFrames node).trans (frames node)⟩

theorem nativeGraphNextNestedRun_inspected (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    {vertices : List V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {dictionaryCalls : Nat}
    (run : NativeGraphNextNestedRun dummy objectValue scratch hash identity malloc vertices registry graph events after result failed slots calls reads costs dictionaryCalls) :
    NativeGraphClientReady dummy objectValue scratch hash registry graph → slots ≤ vertexWeightSum (fun node => (sourceGraphOutgoingTables graph node).length) vertices := by
  induction run with
  | done => intro ready; exact Nat.zero_le _
  | @error source rest registry after graph result outgoing table state events slots calls reads costs reference present actual row =>
    intro ready
    have bound := nativeGraphNextRowRun_inspected dummy objectValue scratch hash _ _ _ _ _ _ row
    have size := congrArg List.length actual
    simp only [List.length_map] at size
    change slots ≤ (sourceGraphOutgoingTables graph source).length + _
    omega
  | @next source rest registry middle after graph next result outgoing table state rowEvents events failed rowSlots rowCalls slots calls dictionaryCalls rowReads reads rowCosts costs reference present actual row tail ih =>
    intro ready
    have bound := nativeGraphNextRowRun_inspected dummy objectValue scratch hash _ _ _ _ _ _ row
    have size := congrArg List.length actual
    simp only [List.length_map] at size
    have nextReady := nativeGraphNextRowRun_normal_ready dummy objectValue scratch hash _ _ _ _ _ _ row rfl ready
    have remaining := ih nextReady
    have frames := nativeGraphNextRowRun_outgoing dummy objectValue scratch hash _ _ _ _ _ _ row ready
    have weight : vertexWeightSum (fun node => (sourceGraphOutgoingTables next node).length) rest =
        vertexWeightSum (fun node => (sourceGraphOutgoingTables graph node).length) rest := by
      apply congrArg (fun weight => vertexWeightSum weight rest)
      funext node
      exact congrArg List.length (sourceGraphOutgoingTables_frame graph next frames node)
    have remainingBound : slots ≤ vertexWeightSum (fun node => (sourceGraphOutgoingTables graph node).length) rest := by
      calc
        slots ≤ vertexWeightSum (fun node => (sourceGraphOutgoingTables next node).length) rest := remaining
        _ = vertexWeightSum (fun node => (sourceGraphOutgoingTables graph node).length) rest := weight
    have rowBound : rowSlots ≤ (sourceGraphOutgoingTables graph source).length := by omega
    change rowSlots + slots ≤ (sourceGraphOutgoingTables graph source).length + vertexWeightSum (fun node => (sourceGraphOutgoingTables graph node).length) rest
    exact Nat.add_le_add rowBound remainingBound

theorem nativeGraphNextNestedRun_key_reads (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    {vertices : List V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {dictionaryCalls : Nat}
    (run : NativeGraphNextNestedRun dummy objectValue scratch hash identity malloc vertices registry graph events after result failed slots calls reads costs dictionaryCalls) :
    (reads.map List.length).sum ≤ 3 * slots := by
  induction run with
  | done => simp
  | error reference present actual row => exact nativeGraphNextRowRun_key_reads dummy objectValue scratch hash _ _ _ _ _ _ row
  | next reference present actual row tail ih =>
    have first := nativeGraphNextRowRun_key_reads dummy objectValue scratch hash _ _ _ _ _ _ row
    simp only [List.map_append, List.sum_append]
    omega

theorem nativeGraphNextNestedRun_dictionary_bound (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    {vertices : List V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {dictionaryCalls : Nat}
    (run : NativeGraphNextNestedRun dummy objectValue scratch hash identity malloc vertices registry graph events after result failed slots calls reads costs dictionaryCalls) :
    1 ≤ dictionaryCalls ∧ dictionaryCalls ≤ vertices.length + 1 := by
  induction run with
  | done | error => exact ⟨by omega, by simp⟩
  | next reference present actual row tail ih => simp only [List.length_cons]; exact ⟨by omega, by omega⟩

theorem nativeGraphNextNestedRun_counts (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    {vertices : List V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {dictionaryCalls : Nat}
    (run : NativeGraphNextNestedRun dummy objectValue scratch hash identity malloc vertices registry graph events after result failed slots calls reads costs dictionaryCalls) :
    reads.length = calls ∧ events.length = costs.length ∧ calls = events.length + (dictionaryCalls - 1) := by
  induction run with
  | done => exact ⟨rfl, rfl, rfl⟩
  | error reference present actual row => exact nativeGraphNextRowRun_counts dummy objectValue scratch hash _ _ _ _ _ _ row
  | next reference present actual row tail ih =>
    have first := nativeGraphNextRowRun_counts dummy objectValue scratch hash _ _ _ _ _ _ row
    have positive := (nativeGraphNextNestedRun_dictionary_bound dummy objectValue scratch hash identity malloc tail).1
    simp only [List.length_append]
    simp only [Bool.false_eq_true, ite_false] at first
    exact ⟨by omega, by omega, by omega⟩

theorem nativeGraphNextRowRun_calls_bound (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (outgoing table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {position : Nat} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphNextRowRun dummy objectValue scratch hash source identity malloc outgoing table state entries position registry graph events after result failed inspected calls reads costs) :
    calls ≤ (pythonSetKeys (entries.map sourceSetProbeSlot)).length + 1 := by
  have projected := nativeGraphNextRowRun_project dummy objectValue scratch hash source identity malloc outgoing table state run
  have bounded := (nativeGraphCallRun_counts dummy objectValue scratch hash projected).2
  simp only [nativeGraphNextRowRequests, List.length_map] at bounded
  have count := nativeGraphNextRowRun_counts dummy objectValue scratch hash source identity malloc outgoing table state run
  cases failed <;> simp only [ite_true, ite_false, Bool.false_eq_true] at count <;> omega

theorem nativeGraphNextNestedRun_calls_bound (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    {vertices : List V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {dictionaryCalls : Nat}
    (run : NativeGraphNextNestedRun dummy objectValue scratch hash identity malloc vertices registry graph events after result failed slots calls reads costs dictionaryCalls) :
    NativeGraphClientReady dummy objectValue scratch hash registry graph → calls ≤ (sourceGraphSuccEdges vertices graph).length + vertices.length := by
  induction run with
  | done => intro ready; exact Nat.zero_le _
  | @error source rest registry after graph result outgoing table state events slots calls reads costs reference present actual row =>
    intro ready
    have first := nativeGraphNextRowRun_calls_bound dummy objectValue scratch hash _ _ _ _ _ _ row
    have keys : pythonSetKeys (state.array.entries.map sourceSetProbeSlot) = sourceGraphSetKeys graph true source := by rw [← actual, sourceGraphOutgoingTables_keys]
    rw [keys] at first
    simp only [sourceGraphSuccEdges, List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    omega
  | @next source rest registry middle after graph next result outgoing table state rowEvents events failed rowSlots rowCalls slots calls dictionaryCalls rowReads reads rowCosts costs reference present actual row tail ih =>
    intro ready
    have first := nativeGraphNextRowRun_calls_bound dummy objectValue scratch hash _ _ _ _ _ _ row
    have keys : pythonSetKeys (state.array.entries.map sourceSetProbeSlot) = sourceGraphSetKeys graph true source := by rw [← actual, sourceGraphOutgoingTables_keys]
    rw [keys] at first
    have nextReady := nativeGraphNextRowRun_normal_ready dummy objectValue scratch hash _ _ _ _ _ _ row rfl ready
    have remaining := ih nextReady
    have frames := nativeGraphNextRowRun_outgoing dummy objectValue scratch hash _ _ _ _ _ _ row ready
    rw [sourceGraphSuccEdges_frame rest graph next frames] at remaining
    change rowCalls + calls ≤ (sourceGraphSuccEdges (source :: rest) graph).length + (source :: rest).length
    simp only [sourceGraphSuccEdges, List.flatMap_cons, List.length_append, List.length_map, List.length_cons] at remaining ⊢
    omega

theorem nativeGraphNextRowRun_membership (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (outgoing table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {position : Nat} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {inspected calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphNextRowRun dummy objectValue scratch hash source identity malloc outgoing table state entries position registry graph events after result false inspected calls reads costs)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) (node key : V) :
    key ∈ sourceGraphSetKeys result false node ↔ key ∈ sourceGraphSetKeys graph false node ∨
      (key, node) ∈ (pythonSetKeys (entries.map sourceSetProbeSlot)).map (fun target => (source, target)) := by
  have projected := nativeGraphNextRowRun_project dummy objectValue scratch hash source identity malloc outgoing table state run
  have same : nativeGraphPredCallRequests ((pythonSetKeys (entries.map sourceSetProbeSlot)).map fun target => (source, target)) (fun _ => identity) (fun _ target => malloc target) =
      nativeGraphNextRowRequests source identity malloc (pythonSetKeys (entries.map sourceSetProbeSlot)) := by
    simp [nativeGraphPredCallRequests, nativeGraphNextRowRequests, List.map_map]
  rw [← same] at projected
  exact nativeGraphPredCallRun_membership dummy objectValue scratch hash _ _ _ projected ready.receivers ready.binding ready.graphValid node key

theorem nativeGraphNextNestedRun_membership (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    {vertices : List V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {dictionaryCalls : Nat}
    (run : NativeGraphNextNestedRun dummy objectValue scratch hash identity malloc vertices registry graph events after result failed slots calls reads costs dictionaryCalls) :
    failed = false → NativeGraphClientReady dummy objectValue scratch hash registry graph → ∀ node key,
      key ∈ sourceGraphSetKeys result false node ↔ key ∈ sourceGraphSetKeys graph false node ∨ (key, node) ∈ sourceGraphSuccEdges vertices graph := by
  induction run with
  | done => intro ok ready node key; simp [sourceGraphSuccEdges]
  | error reference present actual row => intro impossible; cases impossible
  | @next source rest registry middle after graph next result outgoing table state rowEvents events failed rowSlots rowCalls slots calls dictionaryCalls rowReads reads rowCosts costs reference present actual row tail ih =>
    intro ok ready node key
    have nextReady := nativeGraphNextRowRun_normal_ready dummy objectValue scratch hash _ _ _ _ _ _ row rfl ready
    have later := ih ok nextReady node key
    have frames := nativeGraphNextRowRun_outgoing dummy objectValue scratch hash _ _ _ _ _ _ row ready
    rw [sourceGraphSuccEdges_frame rest graph next frames] at later
    have first := nativeGraphNextRowRun_membership dummy objectValue scratch hash _ _ _ _ _ _ row ready node key
    have keys : pythonSetKeys (state.array.entries.map sourceSetProbeSlot) = sourceGraphSetKeys graph true source := by
      rw [← actual, sourceGraphOutgoingTables_keys]
    rw [keys] at first
    rw [later, first]
    simp only [sourceGraphSuccEdges, List.flatMap_cons, List.mem_append, or_assoc]

end LNF.Reducible
