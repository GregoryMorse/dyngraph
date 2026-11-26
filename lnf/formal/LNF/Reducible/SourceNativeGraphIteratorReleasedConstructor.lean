module

public import LNF.Reducible.SourceNativeGraphIteratorReleasedNestedWork
import LNF.Reducible.SourceGraphPredNestedIterator

public section

/-! Actual incoming object births start SAME iterator-created outer field
rows. Object/iterator allocation errors and failed adds retain distinct exact
prefixes. Each actual created client lease is released before proceeding or returning.
Native GC/type/refcount/dictionary realization remains separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeGraphIteratorReleasedConstructorRun (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (vertices : List V) (birthMalloc : V → NativeSetRegistry V → Option Nat) (identity : V → Nat)
    (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : V → NativeSetRegistry V → Option Nat) :
    NativeSetRegistry V → SourceGraphSetState V → List (SourceGraphSetEvent V) → NativeSetRegistry V → SourceGraphSetState V →
      Bool → Nat → List (List NativeOwnedMemoryEvent) → List SourceSetCallCost → List NativeOwnedMemoryEvent → Nat → Nat → Prop where
  | birthError {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} :
      NativeGraphObjectBirthRun (nativeGraphPredBirthRequests vertices birthMalloc) registry (sourceGraphPredDictionaryInit graph) events after result true →
      NativeGraphIteratorReleasedConstructorRun dummy objectValue scratch hash vertices birthMalloc identity malloc iteratorMalloc registry graph events after result true 0 [] [] [] 0 0
  | body {registry born after : NativeSetRegistry V} {graph middle result : SourceGraphSetState V}
      {birthEvents events : List (SourceGraphSetEvent V)} {failed : Bool} {slots attempts dictionaryCalls : Nat}
      {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {releaseEvents : List NativeOwnedMemoryEvent} :
      NativeGraphObjectBirthRun (nativeGraphPredBirthRequests vertices birthMalloc) registry (sourceGraphPredDictionaryInit graph) birthEvents born middle false →
      NativeGraphIteratorReleasedNestedRun dummy objectValue scratch hash identity malloc iteratorMalloc vertices born middle events after result failed slots reads costs releaseEvents attempts dictionaryCalls →
      NativeGraphIteratorReleasedConstructorRun dummy objectValue scratch hash vertices birthMalloc identity malloc iteratorMalloc registry graph (birthEvents ++ events)
        after result failed slots reads costs releaseEvents attempts dictionaryCalls

theorem nativeGraphIteratorReleasedConstructorRun_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (vertices : List V)
    (birthMalloc : V → NativeSetRegistry V → Option Nat)
    (birthValid : ∀ node, node ∈ vertices → NativeGraphObjectMallocProvenance ⟨false, node, birthMalloc node⟩)
    (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    (iteratorMalloc : V → NativeSetRegistry V → Option Nat)
    (iteratorProvenance : ∀ source, source ∈ vertices → NativeSetIteratorMallocProvenance (iteratorMalloc source))
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (sources : ∀ source, source ∈ vertices → ∃ object, graph.refs true source = some object)
    (endpoints : ∀ source target, source ∈ vertices → target ∈ sourceGraphSetKeys graph true source → target ∈ vertices)
    (valid : ∀ source target, source ∈ vertices → target ∈ sourceGraphSetKeys graph true source →
      NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity source, malloc source target⟩) :
    ∃ events after result failed slots reads costs releaseEvents attempts dictionaryCalls,
      NativeGraphIteratorReleasedConstructorRun dummy objectValue scratch hash vertices birthMalloc identity malloc iteratorMalloc registry graph events after result failed slots reads costs releaseEvents attempts dictionaryCalls := by
  obtain ⟨birthEvents, born, middle, birthFailed, births⟩ := nativeGraphPredBirthRun_exists dummy objectValue scratch hash vertices birthMalloc birthValid registry graph ready
  cases birthFailed with
  | true => exact ⟨birthEvents, born, middle, true, 0, [], [], [], 0, 0, .birthError births⟩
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
      have initialPresent : ((sourceGraphPredDictionaryInit graph).refs true source).isSome = true := by simp [sourceGraphPredDictionaryInit, reference]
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
    obtain ⟨events, after, result, failed, slots, reads, costs, releaseEvents, attempts, dictionaryCalls, body⟩ := nativeGraphIteratorReleasedNestedRun_exists dummy dummyPositive dummyBound objectValue scratch hash identity malloc iteratorMalloc
      vertices iteratorProvenance born middle bornReady bornSources bornValid registered
    exact ⟨birthEvents ++ events, after, result, failed, slots, reads, costs, releaseEvents, attempts, dictionaryCalls, .body births body⟩

theorem nativeGraphIteratorReleasedConstructorRun_post (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (vertices : List V) (birthMalloc : V → NativeSetRegistry V → Option Nat) (identity : V → Nat)
    (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : V → NativeSetRegistry V → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {releaseEvents : List NativeOwnedMemoryEvent} {attempts dictionaryCalls : Nat}
    (run : NativeGraphIteratorReleasedConstructorRun dummy objectValue scratch hash vertices birthMalloc identity malloc iteratorMalloc registry graph events after result failed slots reads costs releaseEvents attempts dictionaryCalls)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) :
    NativeGraphSetBinding after result ∧ NativeSetRegistrySeparated scratch after ∧
      (failed = false → NativeGraphClientReady dummy objectValue scratch hash after result) ∧
      (∀ node, sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord graph true node) ∧
      ∃ methodFailed, (methodFailed = true → failed = true) ∧
        SourceGraphSetRun 16 hash nativeSetHashWord64 objectValue events (sourceGraphPredDictionaryInit graph) result methodFailed := by
  have initial := nativeGraphPredDictionaryInit_ready dummy objectValue scratch hash registry graph ready
  have initialFrame : ∀ node, sourceGraphSetObservedRecord (sourceGraphPredDictionaryInit graph) true node = sourceGraphSetObservedRecord graph true node := by
    intro node
    simp [sourceGraphSetObservedRecord, sourceGraphPredDictionaryInit]
  cases run with
  | birthError births =>
    obtain ⟨afterReady, source⟩ := nativeGraphObjectBirthRun_project dummy objectValue scratch hash births initial
    have frames := (nativeGraphPredBirthRun_frames dummy objectValue scratch hash vertices birthMalloc births initial).1
    exact ⟨afterReady.binding, afterReady.receivers.separated, (by intro impossible; cases impossible),
      fun node => (frames node).trans (initialFrame node), false, (by intro impossible; cases impossible), source⟩
  | body births body =>
    obtain ⟨bornReady, birthSource⟩ := nativeGraphObjectBirthRun_project dummy objectValue scratch hash births initial
    have post := nativeGraphIteratorReleasedNestedRun_post dummy dummyPositive objectValue scratch hash identity malloc iteratorMalloc body bornReady
    have frames := (nativeGraphPredBirthRun_frames dummy objectValue scratch hash vertices birthMalloc births initial).1
    obtain ⟨methodFailed, implies, source⟩ := post.2.2.2.2
    exact ⟨post.1, post.2.1, post.2.2.1, fun node => (post.2.2.2.1 node).trans ((frames node).trans (initialFrame node)),
      methodFailed, implies, sourceGraphSetRun_append 16 hash nativeSetHashWord64 objectValue birthSource source⟩

end LNF.Reducible
