module

public import LNF.Reducible.SourceNativeGraphNextNested
import LNF.Reducible.SourceGraphPredNestedIterator

public section

/-! The same native incoming-object birth prefix starts the literal current
word scan/add body. Failed object payload allocation starts no body; failed
add stops native row and outer iteration with its actual partial write.
Iterator creation/protocol objects and dictionary implementation stay open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeGraphNextConstructorRun (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (vertices : List V) (birthMalloc : V → NativeSetRegistry V → Option Nat) (identity : V → Nat)
    (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat) :
    NativeSetRegistry V → SourceGraphSetState V → List (SourceGraphSetEvent V) → NativeSetRegistry V → SourceGraphSetState V →
      Bool → Nat → Nat → List (List NativeOwnedMemoryEvent) → List SourceSetCallCost → Prop where
  | birthError {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} :
      NativeGraphObjectBirthRun (nativeGraphPredBirthRequests vertices birthMalloc) registry (sourceGraphPredDictionaryInit graph) events after result true →
      NativeGraphNextConstructorRun dummy objectValue scratch hash vertices birthMalloc identity malloc registry graph events after result true 0 0 [] []
  | body {registry born after : NativeSetRegistry V} {graph middle result : SourceGraphSetState V}
      {birthEvents events : List (SourceGraphSetEvent V)} {failed : Bool} {slots calls : Nat}
      {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {dictionaryCalls : Nat} :
      NativeGraphObjectBirthRun (nativeGraphPredBirthRequests vertices birthMalloc) registry (sourceGraphPredDictionaryInit graph) birthEvents born middle false →
      NativeGraphNextNestedRun dummy objectValue scratch hash identity malloc vertices born middle events after result failed slots calls reads costs dictionaryCalls →
      NativeGraphNextConstructorRun dummy objectValue scratch hash vertices birthMalloc identity malloc registry graph (birthEvents ++ events) after result failed slots calls reads costs

theorem nativeGraphNextConstructorRun_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (vertices : List V)
    (birthMalloc : V → NativeSetRegistry V → Option Nat)
    (birthValid : ∀ node, node ∈ vertices → NativeGraphObjectMallocProvenance ⟨false, node, birthMalloc node⟩)
    (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (sources : ∀ source, source ∈ vertices → ∃ object, graph.refs true source = some object)
    (endpoints : ∀ source target, source ∈ vertices → target ∈ sourceGraphSetKeys graph true source → target ∈ vertices)
    (valid : ∀ source target, source ∈ vertices → target ∈ sourceGraphSetKeys graph true source →
      NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity source, malloc source target⟩) :
    ∃ events after result failed slots calls reads costs,
      NativeGraphNextConstructorRun dummy objectValue scratch hash vertices birthMalloc identity malloc registry graph events after result failed slots calls reads costs := by
  obtain ⟨birthEvents, born, middle, birthFailed, births⟩ := nativeGraphPredBirthRun_exists dummy objectValue scratch hash vertices birthMalloc birthValid registry graph ready
  cases birthFailed with
  | true => exact ⟨birthEvents, born, middle, true, 0, 0, [], [], .birthError births⟩
  | false =>
    have initial := nativeGraphPredDictionaryInit_ready dummy objectValue scratch hash registry graph ready
    have bornReady := (nativeGraphObjectBirthRun_project dummy objectValue scratch hash births initial).1
    have frames := (nativeGraphPredBirthRun_frames dummy objectValue scratch hash vertices birthMalloc births initial).1
    have keys : ∀ node, sourceGraphSetKeys middle true node = sourceGraphSetKeys graph true node := by
      intro node
      rw [← sourceGraphSetObservedRecord_keys, frames node, sourceGraphSetObservedRecord_keys]
      exact (sourceGraphPredDictionaryInit_keys graph node).2
    have bornSources : ∀ source, source ∈ vertices → ∃ object, middle.refs true source = some object := by
      intro source member
      obtain ⟨object, reference⟩ := sources source member
      have initialPresent : ((sourceGraphPredDictionaryInit graph).refs true source).isSome = true := by
        simp [sourceGraphPredDictionaryInit, reference]
      have present := nativeGraphObjectBirthRun_keeps_reference births true source initialPresent
      cases found : middle.refs true source with
      | none => rw [found] at present; cases present
      | some object => exact ⟨object, rfl⟩
    have bornValid : ∀ source target, source ∈ vertices → target ∈ sourceGraphSetKeys middle true source →
        NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity source, malloc source target⟩ := by
      intro source target member included
      exact valid source target member (by rw [← keys source]; exact included)
    have registered : ∀ source target, source ∈ vertices → target ∈ sourceGraphSetKeys middle true source → ∃ object, middle.refs false target = some object := by
      intro source target member included
      exact nativeGraphPredBirthRun_registered vertices birthMalloc births rfl target (endpoints source target member (by rw [← keys source]; exact included))
    obtain ⟨events, after, result, failed, slots, calls, reads, costs, dictionaryCalls, body⟩ := nativeGraphNextNestedRun_exists dummy dummyPositive dummyBound objectValue scratch hash identity malloc vertices
      born middle bornReady bornSources bornValid registered
    exact ⟨birthEvents ++ events, after, result, failed, slots, calls, reads, costs, .body births body⟩

theorem nativeGraphNextConstructorRun_project (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (vertices : List V) (birthMalloc : V → NativeSetRegistry V → Option Nat) (identity : V → Nat)
    (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphNextConstructorRun dummy objectValue scratch hash vertices birthMalloc identity malloc registry graph events after result failed slots calls reads costs)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) :
    NativeGraphSetBinding after result ∧ NativeSetRegistrySeparated scratch after ∧
      (∃ methodFailed, (methodFailed = true → failed = true) ∧ SourceGraphSetRun 16 hash nativeSetHashWord64 objectValue events (sourceGraphPredDictionaryInit graph) result methodFailed) ∧
      ∀ node, sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord graph true node := by
  have initial := nativeGraphPredDictionaryInit_ready dummy objectValue scratch hash registry graph ready
  have initialFrame : ∀ node, sourceGraphSetObservedRecord (sourceGraphPredDictionaryInit graph) true node = sourceGraphSetObservedRecord graph true node := by
    intro node
    simp [sourceGraphSetObservedRecord, sourceGraphPredDictionaryInit]
  cases run with
  | birthError births =>
    obtain ⟨afterReady, source⟩ := nativeGraphObjectBirthRun_project dummy objectValue scratch hash births initial
    have frames := (nativeGraphPredBirthRun_frames dummy objectValue scratch hash vertices birthMalloc births initial).1
    exact ⟨afterReady.binding, afterReady.receivers.separated, ⟨false, (by intro impossible; cases impossible), source⟩,
      fun node => (frames node).trans (initialFrame node)⟩
  | body births body =>
    obtain ⟨bornReady, birthSource⟩ := nativeGraphObjectBirthRun_project dummy objectValue scratch hash births initial
    obtain ⟨binding, separated, source, frames⟩ := nativeGraphNextNestedRun_project dummy objectValue scratch hash identity malloc body bornReady
    have birthFrames := (nativeGraphPredBirthRun_frames dummy objectValue scratch hash vertices birthMalloc births initial).1
    exact ⟨binding, separated, ⟨_, id, sourceGraphSetRun_append 16 hash nativeSetHashWord64 objectValue birthSource source⟩,
      fun node => (frames node).trans ((birthFrames node).trans (initialFrame node))⟩

theorem nativeGraphNextConstructorRun_membership (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (vertices : List V) (birthMalloc : V → NativeSetRegistry V → Option Nat) (identity : V → Nat)
    (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {slots calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphNextConstructorRun dummy objectValue scratch hash vertices birthMalloc identity malloc registry graph events after result false slots calls reads costs)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) (node key : V) :
    key ∈ sourceGraphSetKeys result false node ↔ key ∈ vertices ∧ node ∈ sourceGraphSetKeys graph true key := by
  cases run with
  | body births body =>
    rename_i born middle birthEvents bodyEvents dictionaryCalls
    have initial := nativeGraphPredDictionaryInit_ready dummy objectValue scratch hash registry graph ready
    have bornReady := (nativeGraphObjectBirthRun_project dummy objectValue scratch hash births initial).1
    have birthFrames := nativeGraphPredBirthRun_frames dummy objectValue scratch hash vertices birthMalloc births initial
    have empty := birthFrames.2 (fun node => (sourceGraphPredDictionaryInit_keys graph node).1)
    have keys : ∀ node, sourceGraphSetKeys middle true node = sourceGraphSetKeys graph true node := by
      intro node
      rw [← sourceGraphSetObservedRecord_keys, birthFrames.1 node, sourceGraphSetObservedRecord_keys]
      exact (sourceGraphPredDictionaryInit_keys graph node).2
    rw [nativeGraphNextNestedRun_membership dummy objectValue scratch hash identity malloc body rfl bornReady node key, empty node]
    simp only [List.not_mem_nil, false_or, sourceGraphSuccEdges_membership, keys]

theorem nativeGraphNextConstructorRun_read_bound (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (vertices : List V) (birthMalloc : V → NativeSetRegistry V → Option Nat) (identity : V → Nat)
    (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots calls : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphNextConstructorRun dummy objectValue scratch hash vertices birthMalloc identity malloc registry graph events after result failed slots calls reads costs)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) :
    (reads.map List.length).sum + 3 * calls ≤
      3 * vertexWeightSum (fun node => (sourceGraphOutgoingTables graph node).length) vertices + 3 * calls := by
  cases run with
  | birthError births => simp
  | body births body =>
    rename_i born middle birthEvents bodyEvents dictionaryCalls
    have initial := nativeGraphPredDictionaryInit_ready dummy objectValue scratch hash registry graph ready
    have bornReady := (nativeGraphObjectBirthRun_project dummy objectValue scratch hash births initial).1
    have inspected := nativeGraphNextNestedRun_inspected dummy objectValue scratch hash identity malloc body bornReady
    have words := nativeGraphNextNestedRun_key_reads dummy objectValue scratch hash identity malloc body
    have frames := (nativeGraphPredBirthRun_frames dummy objectValue scratch hash vertices birthMalloc births initial).1
    have tableFrame : ∀ node, sourceGraphOutgoingTables middle node = sourceGraphOutgoingTables graph node := by
      intro node
      unfold sourceGraphOutgoingTables
      rw [frames node]
      simp only [sourceGraphSetObservedRecord, sourceGraphPredDictionaryInit]
      rfl
    have weight : vertexWeightSum (fun node => (sourceGraphOutgoingTables middle node).length) vertices =
        vertexWeightSum (fun node => (sourceGraphOutgoingTables graph node).length) vertices := by
      apply congrArg (fun weight => vertexWeightSum weight vertices)
      funext node
      exact congrArg List.length (tableFrame node)
    have bound : slots ≤ vertexWeightSum (fun node => (sourceGraphOutgoingTables graph node).length) vertices := by
      calc
        slots ≤ _ := inspected
        _ = _ := weight
    omega

end LNF.Reducible
