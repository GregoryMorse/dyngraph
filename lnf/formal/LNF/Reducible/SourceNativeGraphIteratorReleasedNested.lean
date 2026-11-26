module

public import LNF.Reducible.SourceNativeGraphIteratorReleasedRowWork
import LNF.Reducible.SourceGraphPredNestedIterator

public section

/-! Outer dictionary order starts each actual iterator-created field row on
the current shared registry. Creation or add failure stops before another row.
Each created row releases its client payload before the next outer vertex.
Dictionary/GC/refcount/library implementation remains an explicit boundary. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeGraphIteratorReleasedNestedRun (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    (iteratorMalloc : V → NativeSetRegistry V → Option Nat) :
    List V → NativeSetRegistry V → SourceGraphSetState V → List (SourceGraphSetEvent V) → NativeSetRegistry V → SourceGraphSetState V →
      Bool → Nat → List (List NativeOwnedMemoryEvent) → List SourceSetCallCost → List NativeOwnedMemoryEvent → Nat → Nat → Prop where
  | done (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) :
      NativeGraphIteratorReleasedNestedRun dummy objectValue scratch hash identity malloc iteratorMalloc [] registry graph [] registry graph false 0 [] [] [] 0 1
  | next {source : V} {rest : List V} {registry middle after : NativeSetRegistry V} {graph nextGraph result : SourceGraphSetState V}
      {object table : Nat} {state : SourceSetStoredState V} {answer : Option Nat} {fields : Option NativeSetIteratorFields}
      {rowEvents events : List (SourceGraphSetEvent V)} {failed : Bool} {rowSlots slots attempts dictionaryCalls : Nat}
      {rowReads reads : List (List NativeOwnedMemoryEvent)} {rowCosts costs : List SourceSetCallCost}
      {rowReleaseEvents releaseEvents : List NativeOwnedMemoryEvent} :
      graph.refs true source = some object → registry.records object = some (table, state) →
      sourceGraphOutgoingTables graph source = state.array.entries.map sourceSetProbeSlot →
      NativeGraphIteratorReleasedRowRun dummy objectValue scratch hash source (identity source) (malloc source) (iteratorMalloc source) object table state
        registry graph answer rowEvents middle nextGraph fields false rowSlots rowReads rowCosts rowReleaseEvents →
      NativeGraphIteratorReleasedNestedRun dummy objectValue scratch hash identity malloc iteratorMalloc rest middle nextGraph events after result failed slots reads costs releaseEvents attempts dictionaryCalls →
      NativeGraphIteratorReleasedNestedRun dummy objectValue scratch hash identity malloc iteratorMalloc (source :: rest) registry graph (rowEvents ++ events)
        after result failed (rowSlots + slots) (rowReads ++ reads) (rowCosts ++ costs) (rowReleaseEvents ++ releaseEvents) (attempts + 1) (dictionaryCalls + 1)
  | error {source : V} {rest : List V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
      {object table : Nat} {state : SourceSetStoredState V} {answer : Option Nat} {fields : Option NativeSetIteratorFields}
      {events : List (SourceGraphSetEvent V)} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
      {releaseEvents : List NativeOwnedMemoryEvent} :
      graph.refs true source = some object → registry.records object = some (table, state) →
      sourceGraphOutgoingTables graph source = state.array.entries.map sourceSetProbeSlot →
      NativeGraphIteratorReleasedRowRun dummy objectValue scratch hash source (identity source) (malloc source) (iteratorMalloc source) object table state
        registry graph answer events after result fields true slots reads costs releaseEvents →
      NativeGraphIteratorReleasedNestedRun dummy objectValue scratch hash identity malloc iteratorMalloc (source :: rest) registry graph events after result true slots reads costs releaseEvents 1 1

theorem nativeGraphIteratorReleasedNestedRun_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (identity : V → Nat)
    (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : V → NativeSetRegistry V → Option Nat)
    (vertices : List V) (iteratorProvenance : ∀ source, source ∈ vertices → NativeSetIteratorMallocProvenance (iteratorMalloc source))
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (sources : ∀ source, source ∈ vertices → ∃ object, graph.refs true source = some object)
    (valid : ∀ source target, source ∈ vertices → target ∈ sourceGraphSetKeys graph true source →
      NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity source, malloc source target⟩)
    (registered : ∀ source target, source ∈ vertices → target ∈ sourceGraphSetKeys graph true source → ∃ object, graph.refs false target = some object) :
    ∃ events after result failed slots reads costs releaseEvents attempts dictionaryCalls,
      NativeGraphIteratorReleasedNestedRun dummy objectValue scratch hash identity malloc iteratorMalloc vertices registry graph events after result failed slots reads costs releaseEvents attempts dictionaryCalls := by
  induction vertices generalizing registry graph with
  | nil => exact ⟨[], registry, graph, false, 0, [], [], [], 0, 1, .done registry graph⟩
  | cons source rest ih =>
    obtain ⟨object, reference⟩ := sources source List.mem_cons_self
    obtain ⟨table, state, answer, rowEvents, beforeRelease, nextGraph, fields, rowFailed, rowSlots, rowReads, rowCosts, present, actual, rawRow⟩ :=
      nativeGraphIteratorRowStart_exists dummy dummyPositive dummyBound objectValue scratch hash source (identity source) (malloc source) (iteratorMalloc source)
        (iteratorProvenance source List.mem_cons_self) registry graph ready object reference
        (fun target member => valid source target List.mem_cons_self member) (fun target member => registered source target List.mem_cons_self member)
    obtain ⟨middle, rowReleaseEvents, row⟩ := nativeGraphIteratorReleasedRowRun_exists dummy dummyPositive objectValue scratch hash source (identity source) (malloc source) (iteratorMalloc source) object table state rawRow ready reference present
    cases rowFailed with
    | true => exact ⟨rowEvents, middle, nextGraph, true, rowSlots, rowReads, rowCosts, rowReleaseEvents, 1, 1, .error reference present actual row⟩
    | false =>
      have nextReady := (nativeGraphIteratorReleasedRowRun_post dummy dummyPositive objectValue scratch hash source (identity source) (malloc source) (iteratorMalloc source) object table state row ready reference present).2.2.1 rfl
      have refs := nativeGraphIteratorReleasedRowRun_refs dummy objectValue scratch hash source (identity source) (malloc source) (iteratorMalloc source) object table state row
      have frames := nativeGraphIteratorReleasedRowRun_outgoing dummy objectValue scratch hash source (identity source) (malloc source) (iteratorMalloc source) object table state row ready.graphValid
      have keys : ∀ node, sourceGraphSetKeys nextGraph true node = sourceGraphSetKeys graph true node := by
        intro node
        rw [← sourceGraphSetObservedRecord_keys, frames node, sourceGraphSetObservedRecord_keys]
      have laterSources : ∀ source, source ∈ rest → ∃ object, nextGraph.refs true source = some object := by
        intro later member
        obtain ⟨object, ref⟩ := sources later (List.mem_cons_of_mem source member)
        exact ⟨object, by rw [refs]; exact ref⟩
      have laterValid : ∀ source target, source ∈ rest → target ∈ sourceGraphSetKeys nextGraph true source →
          NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity source, malloc source target⟩ := by
        intro later target member included
        exact valid later target (List.mem_cons_of_mem source member) (by rw [← keys later]; exact included)
      have laterRegistered : ∀ source target, source ∈ rest → target ∈ sourceGraphSetKeys nextGraph true source → ∃ object, nextGraph.refs false target = some object := by
        intro later target member included
        obtain ⟨object, ref⟩ := registered later target (List.mem_cons_of_mem source member) (by rw [← keys later]; exact included)
        exact ⟨object, by rw [refs]; exact ref⟩
      obtain ⟨events, after, result, failed, slots, reads, costs, releaseEvents, attempts, dictionaryCalls, tail⟩ := ih
        (fun later member => iteratorProvenance later (List.mem_cons_of_mem source member)) middle nextGraph nextReady laterSources laterValid laterRegistered
      exact ⟨rowEvents ++ events, after, result, failed, rowSlots + slots, rowReads ++ reads, rowCosts ++ costs, rowReleaseEvents ++ releaseEvents, attempts + 1, dictionaryCalls + 1, .next reference present actual row tail⟩

theorem nativeGraphIteratorReleasedNestedRun_post (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : V → NativeSetRegistry V → Option Nat)
    {vertices : List V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {releaseEvents : List NativeOwnedMemoryEvent} {attempts dictionaryCalls : Nat}
    (run : NativeGraphIteratorReleasedNestedRun dummy objectValue scratch hash identity malloc iteratorMalloc vertices registry graph events after result failed slots reads costs releaseEvents attempts dictionaryCalls) :
    NativeGraphClientReady dummy objectValue scratch hash registry graph →
      NativeGraphSetBinding after result ∧ NativeSetRegistrySeparated scratch after ∧
      (failed = false → NativeGraphClientReady dummy objectValue scratch hash after result) ∧
      (∀ node, sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord graph true node) ∧
      ∃ methodFailed, (methodFailed = true → failed = true) ∧ SourceGraphSetRun 16 hash nativeSetHashWord64 objectValue events graph result methodFailed := by
  induction run with
  | done => intro ready; exact ⟨ready.binding, ready.receivers.separated, fun _ => ready, fun _ => rfl, false, (by intro impossible; cases impossible), .done _⟩
  | error reference present actual row =>
    intro ready
    have post := nativeGraphIteratorReleasedRowRun_post dummy dummyPositive objectValue scratch hash _ _ _ _ _ _ _ row ready reference present
    exact ⟨post.1, post.2.1, post.2.2.1, nativeGraphIteratorReleasedRowRun_outgoing dummy objectValue scratch hash _ _ _ _ _ _ _ row ready.graphValid,
      nativeGraphIteratorReleasedRowRun_source dummy objectValue scratch hash _ _ _ _ _ _ _ row⟩
  | @next source rest registry middle after graph nextGraph result object table state answer fields rowEvents events failed rowSlots slots attempts dictionaryCalls rowReads reads rowCosts costs rowReleaseEvents releaseEvents reference present actual row tail ih =>
    intro ready
    have post := nativeGraphIteratorReleasedRowRun_post dummy dummyPositive objectValue scratch hash _ _ _ _ _ _ _ row ready reference present
    have later := ih (post.2.2.1 rfl)
    have frames := nativeGraphIteratorReleasedRowRun_outgoing dummy objectValue scratch hash _ _ _ _ _ _ _ row ready.graphValid
    obtain ⟨firstFailed, firstImplies, firstSource⟩ := nativeGraphIteratorReleasedRowRun_source dummy objectValue scratch hash _ _ _ _ _ _ _ row
    have firstNormal : firstFailed = false := by cases firstFailed with | false => rfl | true => cases firstImplies rfl
    rw [firstNormal] at firstSource
    obtain ⟨methodFailed, implies, sourceRun⟩ := later.2.2.2.2
    exact ⟨later.1, later.2.1, later.2.2.1, fun node => (later.2.2.2.1 node).trans (frames node), methodFailed, implies,
      sourceGraphSetRun_append 16 hash nativeSetHashWord64 objectValue firstSource sourceRun⟩

end LNF.Reducible
