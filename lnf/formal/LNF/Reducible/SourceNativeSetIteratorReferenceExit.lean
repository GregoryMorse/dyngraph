module

public import LNF.Reducible.SourceNativeGraphIteratorReferenceFrame

public section

/-! One acquired set reference is decremented exactly once. Normal exhaustion
has cleared si_set, so its set decrement precedes the later NULL XDECREF read;
early failed-add teardown reads attached si_set before decrement. Both end in
client payload release. GC/untrack/iterator-header/type dispatch stay separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

inductive NativeSetIteratorReferenceExitRun (registry : NativeSetRegistry V) (iterator object count : Nat) (fields : NativeSetIteratorFields) :
    Bool → NativeSetRegistry V → List NativeOwnedMemoryEvent → Prop where
  | exhausted {afterCount : NativeWordHeap} {referenceEvents : List NativeOwnedMemoryEvent} :
      fields.setPointer = 0 →
      NativeReferenceCountRun registry.allocations registry.heap object false (count + 1) afterCount false referenceEvents →
      NativeOwnedWordRead registry.allocations afterCount (nativeSetIteratorBuffer iterator) 2 0 →
      nativeSetIteratorBuffer iterator ∈ registry.allocations →
      NativeSetIteratorReferenceExitRun registry iterator object count fields false
        (nativeSetIteratorRetireRegistry (nativeSetIteratorAfterRegistry registry afterCount) iterator)
        (referenceEvents ++ [.read (nativeSetIteratorBuffer iterator) 2 0])
  | stopped {afterCount : NativeWordHeap} {referenceEvents : List NativeOwnedMemoryEvent} :
      fields.setPointer = object → 0 < object →
      NativeOwnedWordRead registry.allocations registry.heap (nativeSetIteratorBuffer iterator) 2 object →
      NativeReferenceCountRun registry.allocations registry.heap object false (count + 1) afterCount false referenceEvents →
      nativeSetIteratorBuffer iterator ∈ registry.allocations →
      NativeSetIteratorReferenceExitRun registry iterator object count fields true
        (nativeSetIteratorRetireRegistry (nativeSetIteratorAfterRegistry registry afterCount) iterator)
        (.read (nativeSetIteratorBuffer iterator) 2 object :: referenceEvents)

theorem nativeSetIteratorReferenceExitRun_exists (registry : NativeSetRegistry V) (iterator object count : Nat) (fields : NativeSetIteratorFields)
    (failed : Bool) (pointer : fields.setPointer = if failed then object else 0) (objectPositive : 0 < object)
    (live : nativeSetIteratorBuffer iterator ∈ registry.allocations) (words : NativeSetIteratorWords registry.heap iterator fields)
    (referenceOwned : NativeWordOwns registry.allocations (nativeReferenceCountBuffer object)) (observed : registry.heap object = some (count + 1))
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (separate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) (nativeSetIteratorBuffer iterator)) :
    ∃ after events, NativeSetIteratorReferenceExitRun registry iterator object count fields failed after events := by
  have decref : NativeReferenceCountRun registry.allocations registry.heap object false (count + 1) (nativeWordStore registry.heap object count) false
      [.read (nativeReferenceCountBuffer object) 0 (count + 1), .write (.store (nativeReferenceCountBuffer object) 0 count)] := by
    have run := nativeReferenceCountRun_exists registry.allocations registry.heap object (count + 1) referenceOwned observed (by omega) bounded false (by intro impossible; cases impossible)
    have notLast : count + 1 ≠ 1 := by omega
    simpa [nativeReferenceCountResult, notLast, Nat.ne_of_gt positive] using run
  have owned : NativeWordOwns registry.allocations (nativeSetIteratorBuffer iterator) := ⟨_, live, nativeWordSubview_refl _⟩
  cases failed with
  | false =>
    have afterWords := nativeSetIteratorWords_frame registry.heap _ iterator fields words (nativeReferenceCountRun_frame registry.allocations registry.heap object decref _ separate)
    have read := (nativeSetIteratorWords_read registry.allocations _ iterator fields owned afterWords).1
    simp only [ite_false, Bool.false_eq_true] at pointer
    rw [pointer] at read
    exact ⟨_, _, .exhausted pointer decref read live⟩
  | true =>
    have read := (nativeSetIteratorWords_read registry.allocations registry.heap iterator fields owned words).1
    simp only [ite_true] at pointer
    rw [pointer] at read
    exact ⟨_, _, .stopped pointer objectPositive read decref live⟩

theorem nativeSetIteratorReferenceExitRun_project (registry : NativeSetRegistry V) (iterator object count : Nat) (fields : NativeSetIteratorFields)
    {failed : Bool} {after : NativeSetRegistry V} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorReferenceExitRun registry iterator object count fields failed after events) :
    ∃ afterCount,
      NativeOwnedMemoryRun registry.allocations events registry.heap afterCount ∧
      NativeWordReleaseStep registry.allocations afterCount (nativeSetIteratorBuffer iterator) after.allocations after.heap ∧
      after.records = registry.records ∧ afterCount object = some count ∧ events.length = 3 := by
  cases run with
  | exhausted pointer reference read live =>
    rename_i afterCount referenceEvents
    have counter := (nativeReferenceCountRun_result _ _ object reference).1
    have length := (nativeReferenceCountRun_result _ _ object reference).2.2.2
    exact ⟨_, nativeOwnedMemoryRun_append _ (nativeReferenceCountRun_memory _ _ object reference) (.next (.read read) (.done _)),
      nativeSetIteratorRetireRegistry_release (nativeSetIteratorAfterRegistry registry afterCount) iterator live, rfl, by simpa [nativeReferenceCountResult] using counter, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
  | stopped pointer objectPositive read reference live =>
    rename_i afterCount referenceEvents
    have counter := (nativeReferenceCountRun_result _ _ object reference).1
    have length := (nativeReferenceCountRun_result _ _ object reference).2.2.2
    exact ⟨_, nativeOwnedMemoryRun_append _ (.next (.read read) (.done _)) (nativeReferenceCountRun_memory _ _ object reference),
      nativeSetIteratorRetireRegistry_release (nativeSetIteratorAfterRegistry registry afterCount) iterator live, rfl, by simpa [nativeReferenceCountResult] using counter, by simp only [List.length_cons]; omega⟩

theorem nativeSetIteratorReferenceExitRun_retained (registry : NativeSetRegistry V) (iterator object count : Nat) (fields : NativeSetIteratorFields)
    {failed : Bool} {after : NativeSetRegistry V} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorReferenceExitRun registry iterator object count fields failed after events)
    (valid : NativeWordAllocationsValid registry.allocations)
    (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeSetObjectBuffer object)) :
    after.heap object = some count ∧ ¬ NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator) := by
  have member : NativeWordMember (nativeSetObjectBuffer object) object := nativeWordAddress_member _ 0 (by change 0 < 25; decide)
  cases run with
  | exhausted pointer reference read live =>
    rename_i afterCount referenceEvents
    have counter := (nativeReferenceCountRun_result _ _ object reference).1
    exact ⟨(nativeWordRetireHeap_frame afterCount _ _ separate object member).trans (by simpa [nativeReferenceCountResult] using counter),
      (nativeSetIteratorRetireRegistry_invalid (nativeSetIteratorAfterRegistry registry afterCount) iterator valid live).1⟩
  | stopped pointer objectPositive read reference live =>
    rename_i afterCount referenceEvents
    have counter := (nativeReferenceCountRun_result _ _ object reference).1
    exact ⟨(nativeWordRetireHeap_frame afterCount _ _ separate object member).trans (by simpa [nativeReferenceCountResult] using counter),
      (nativeSetIteratorRetireRegistry_invalid (nativeSetIteratorAfterRegistry registry afterCount) iterator valid live).1⟩

theorem nativeSetIteratorReferenceExitRun_events (registry : NativeSetRegistry V) (iterator object count : Nat) (fields : NativeSetIteratorFields)
    {failed : Bool} {after : NativeSetRegistry V} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorReferenceExitRun registry iterator object count fields failed after events) :
    events = if failed then
      [.read (nativeSetIteratorBuffer iterator) 2 object, .read (nativeReferenceCountBuffer object) 0 (count + 1), .write (.store (nativeReferenceCountBuffer object) 0 count)]
    else [.read (nativeReferenceCountBuffer object) 0 (count + 1), .write (.store (nativeReferenceCountBuffer object) 0 count), .read (nativeSetIteratorBuffer iterator) 2 0] := by
  have trace : ∀ {oldCount afterCount deallocate referenceEvents},
      NativeReferenceCountRun registry.allocations registry.heap object false oldCount afterCount deallocate referenceEvents →
      referenceEvents = [.read (nativeReferenceCountBuffer object) 0 oldCount, .write (.store (nativeReferenceCountBuffer object) 0 (oldCount - 1))] := by
    intro oldCount afterCount deallocate referenceEvents reference
    cases reference
    rfl
  cases run with
  | exhausted pointer reference read live => simp only [trace reference, Nat.add_sub_cancel, Bool.false_eq_true, ite_false, List.cons_append, List.nil_append]
  | stopped pointer objectPositive read reference live => simp only [trace reference, Nat.add_sub_cancel, ite_true]

variable [DecidableEq V]

theorem nativeSetIteratorReferenceExitRun_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator object table count : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (fields : NativeSetIteratorFields) {failed : Bool} {after : NativeSetRegistry V} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorReferenceExitRun registry iterator object count fields failed after events)
    (protectedIterator : NativeSetIteratorProtected scratch registry iterator) :
    NativeGraphClientReady dummy objectValue scratch hash after graph := by
  cases run with
  | exhausted pointer reference read live =>
    have counterReady := nativeReferenceCountRun_registry_ready dummy objectValue scratch hash registry graph ready object table state present reference
    exact nativeSetIteratorRetireRegistry_ready dummy objectValue scratch hash _ graph counterReady iterator protectedIterator (protectedIterator object table state present).2.2.symm
  | stopped pointer objectPositive read reference live =>
    have counterReady := nativeReferenceCountRun_registry_ready dummy objectValue scratch hash registry graph ready object table state present reference
    exact nativeSetIteratorRetireRegistry_ready dummy objectValue scratch hash _ graph counterReady iterator protectedIterator (protectedIterator object table state present).2.2.symm

end LNF.Reducible
