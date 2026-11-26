module

public import LNF.Reducible.SourceNativeGraphIteratorReleasedConstructor
import LNF.Reducible.SourceGraphPredNestedIterator

public section

/-! The SAME incoming births and iterator-created constructor derive normal
transpose and finite source primitive/API bounds on every outcome. GC allocator,
refcount/exception/dictionary implementation and machine costs stay open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGraphIteratorReleasedConstructorRun_membership (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (vertices : List V) (birthMalloc : V → NativeSetRegistry V → Option Nat) (identity : V → Nat)
    (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : V → NativeSetRegistry V → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {releaseEvents : List NativeOwnedMemoryEvent} {attempts dictionaryCalls : Nat}
    (run : NativeGraphIteratorReleasedConstructorRun dummy objectValue scratch hash vertices birthMalloc identity malloc iteratorMalloc registry graph events after result failed slots reads costs releaseEvents attempts dictionaryCalls)
    (ok : failed = false) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) (node key : V) :
    key ∈ sourceGraphSetKeys result false node ↔ key ∈ vertices ∧ node ∈ sourceGraphSetKeys graph true key := by
  cases run with
  | birthError => cases ok
  | body births body =>
    rename_i born middle birthEvents bodyEvents
    have initial := nativeGraphPredDictionaryInit_ready dummy objectValue scratch hash registry graph ready
    have bornReady := (nativeGraphObjectBirthRun_project dummy objectValue scratch hash births initial).1
    have frames := nativeGraphPredBirthRun_frames dummy objectValue scratch hash vertices birthMalloc births initial
    have empty := frames.2 (fun node => (sourceGraphPredDictionaryInit_keys graph node).1)
    have keys : ∀ node, sourceGraphSetKeys middle true node = sourceGraphSetKeys graph true node := by
      intro node
      rw [← sourceGraphSetObservedRecord_keys, frames.1 node, sourceGraphSetObservedRecord_keys]
      exact (sourceGraphPredDictionaryInit_keys graph node).2
    rw [nativeGraphIteratorReleasedNestedRun_membership dummy dummyPositive objectValue scratch hash identity malloc iteratorMalloc body ok bornReady node key, empty node]
    simp only [List.not_mem_nil, false_or, sourceGraphSuccEdges_membership, keys]

theorem nativeGraphIteratorReleasedConstructorRun_bounds (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (vertices : List V) (birthMalloc : V → NativeSetRegistry V → Option Nat) (identity : V → Nat)
    (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : V → NativeSetRegistry V → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {releaseEvents : List NativeOwnedMemoryEvent} {attempts dictionaryCalls : Nat}
    (run : NativeGraphIteratorReleasedConstructorRun dummy objectValue scratch hash vertices birthMalloc identity malloc iteratorMalloc registry graph events after result failed slots reads costs releaseEvents attempts dictionaryCalls)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) :
    slots ≤ vertexWeightSum (fun node => (sourceGraphOutgoingTables graph node).length) vertices ∧
      reads.length ≤ (sourceGraphSuccEdges vertices graph).length + vertices.length ∧ attempts ≤ vertices.length ∧ dictionaryCalls ≤ vertices.length + 1 ∧
      (reads.map List.length).sum + releaseEvents.length ≤ 2 * vertexWeightSum (fun node => (sourceGraphOutgoingTables graph node).length) vertices +
        10 * ((sourceGraphSuccEdges vertices graph).length + vertices.length) + vertices.length := by
  cases run with
  | birthError => simp
  | body births body =>
    rename_i born middle birthEvents bodyEvents
    have initial := nativeGraphPredDictionaryInit_ready dummy objectValue scratch hash registry graph ready
    have bornReady := (nativeGraphObjectBirthRun_project dummy objectValue scratch hash births initial).1
    have inspected := nativeGraphIteratorReleasedNestedRun_inspected dummy dummyPositive objectValue scratch hash identity malloc iteratorMalloc body bornReady
    have calls := nativeGraphIteratorReleasedNestedRun_calls_bound dummy dummyPositive objectValue scratch hash identity malloc iteratorMalloc body bornReady
    have counts := nativeGraphIteratorReleasedNestedRun_counts dummy objectValue scratch hash identity malloc iteratorMalloc body
    have birthFrames := (nativeGraphPredBirthRun_frames dummy objectValue scratch hash vertices birthMalloc births initial).1
    have frames : ∀ node, sourceGraphSetObservedRecord middle true node = sourceGraphSetObservedRecord graph true node := by
      intro node
      rw [birthFrames node]
      simp [sourceGraphSetObservedRecord, sourceGraphPredDictionaryInit]
    have tables : ∀ node, sourceGraphOutgoingTables middle node = sourceGraphOutgoingTables graph node := by
      intro node
      unfold sourceGraphOutgoingTables
      rw [frames node]
    have weight : vertexWeightSum (fun node => (sourceGraphOutgoingTables middle node).length) vertices =
        vertexWeightSum (fun node => (sourceGraphOutgoingTables graph node).length) vertices := by
      apply congrArg (fun weight => vertexWeightSum weight vertices)
      funext node
      exact congrArg List.length (tables node)
    rw [weight] at inspected
    rw [sourceGraphSuccEdges_frame vertices graph middle frames] at calls
    have dictionary : dictionaryCalls ≤ vertices.length + 1 := by
      cases failed <;> simp only [ite_true, ite_false, Bool.false_eq_true] at counts <;> omega
    exact ⟨inspected, calls, counts.2.1, dictionary, by have words := counts.2.2.2.1; have released := counts.2.2.2.2; omega⟩

end LNF.Reducible
