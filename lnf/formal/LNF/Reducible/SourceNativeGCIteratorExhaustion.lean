module

public import LNF.Reducible.SourceNativeGraphGCIteratorRowWork

public section

/-! Normal setiter_next exhaustion clears si_set then decrements the held
set reference before returning NULL. This two-expression counter body follows
the SAME completed GC-created word row. Whole GC ownership remains live;
caller iterator DECREF/destructor/untrack/GC_Del/free are subsequent phases.
No borrowed six-word allocation is retired here. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeGCIteratorNormalExhaustionRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object count : Nat) :
    NativeWordHeap → List NativeOwnedMemoryEvent → Prop where
  | finish {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} : heap (iterator + 16) = some 0 →
      NativeReferenceCountRun allocations heap object false (count + 1) after false events →
      NativeGCIteratorNormalExhaustionRun allocations heap iterator object count after events

theorem nativeGCIteratorNormalExhaustionRun_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object count : Nat)
    (detached : heap (iterator + 16) = some 0) (owned : NativeWordOwns allocations (nativeReferenceCountBuffer object))
    (observed : heap object = some (count + 1)) (positive : 0 < count) (bounded : count + 1 < 2 ^ 63) :
    NativeGCIteratorNormalExhaustionRun allocations heap iterator object count (nativeWordStore heap object count)
      [.read (nativeReferenceCountBuffer object) 0 (count + 1), .write (.store (nativeReferenceCountBuffer object) 0 count)] := by
  have reference := nativeReferenceCountRun_exists allocations heap object (count + 1) owned observed (by omega) bounded false (by intro impossible; cases impossible)
  have notLast : count + 1 ≠ 1 := by omega
  exact .finish detached (by simpa [nativeReferenceCountResult, notLast, Nat.ne_of_gt positive] using reference)

theorem nativeReferenceCountRun_scalar (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object : Nat)
    {adding : Bool} {count : Nat} {after : NativeWordHeap} {deallocate : Bool} {events : List NativeOwnedMemoryEvent}
    (run : NativeReferenceCountRun allocations heap object adding count after deallocate events) : NativeScalarWordTrace events := by
  cases run <;> simp [NativeScalarWordTrace, nativeScalarWordEventByte]

theorem nativeGCIteratorNormalExhaustionRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object count : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeGCIteratorNormalExhaustionRun allocations heap iterator object count after events) :
    NativeOwnedMemoryRun allocations events heap after ∧ after object = some count ∧ events.length = 2 ∧ NativeScalarWordTrace events := by
  cases run with
  | finish detached reference =>
    have result := nativeReferenceCountRun_result allocations heap object reference
    refine ⟨nativeReferenceCountRun_memory allocations heap object reference, by simpa [nativeReferenceCountResult] using result.1, result.2.2.2, ?_⟩
    exact nativeReferenceCountRun_scalar allocations heap object reference

theorem nativeGCIteratorNormalExhaustionRun_byte (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (iterator object count : Nat) {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeGCIteratorNormalExhaustionRun allocations (nativeAlignedByteWordHeap heap) iterator object count after events) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧ NativeOwnedByteRun allocations (nativeScalarWordTraceBytes events) heap afterHeap ∧
      (nativeScalarWordTraceBytes events).length = 2 := by
  have memory := nativeGCIteratorNormalExhaustionRun_memory allocations _ iterator object count run
  obtain ⟨afterHeap, matching, actual⟩ := nativeOwnedScalarMemoryRun_byte allocations valid memory.1 memory.2.2.2 heap rfl
  exact ⟨afterHeap, matching, actual, (nativeScalarWordTraceBytes_length events memory.2.2.2).trans memory.2.2.1⟩

variable {dummy : Nat} {objectValue : Nat → V} {scratch : Nat} {hash : V → Int}
variable {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {object table count type tstate interpGCOffset : Nat}
variable {state : SourceSetStoredState V} {source : V} {identity iterator slots : Nat} {fields : NativeSetIteratorFields}
variable {malloc : V → NativeSetReceiverState V → Nat → Option Nat} {gcMalloc : NativeSetRegistry V → Nat → Option Nat}
variable {addresses : NativeGCControlAddresses} {values : NativeGCControlValues} {events : List (SourceGraphSetEvent V)}
variable {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {creationEvents : List NativeByteMemoryEvent}

theorem nativeGraphGCIteratorRowRun_normal_exhaustion_exists
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some false) slots reads costs creationEvents) :
    ∃ afterHeap exitEvents, NativeGCIteratorNormalExhaustionRun after.allocations after.heap iterator object count afterHeap exitEvents := by
  have completed := nativeGraphGCIteratorRowRun_completed_post initial dummyPositive reference row
  have post := nativeGraphGCIteratorRowRun_post initial dummyPositive reference row
  obtain ⟨gcBase, sameIterator, live, owned, protectedGC, header, observed, tracked, headPositive⟩ := post.2.2.2 iterator rfl
  have detached : after.heap (iterator + 16) = some 0 := by
    have pointer := completed.2.1
    simp only [Bool.false_eq_true, ite_false] at pointer
    exact completed.1.words.1.trans (congrArg some pointer)
  have referenceOwned := nativeWordOwns_subview after.allocations _ _ completed.2.2.storage.1 (nativeReferenceCountBuffer_set_subview object)
  exact ⟨_, _, nativeGCIteratorNormalExhaustionRun_exists after.allocations after.heap iterator object count detached referenceOwned observed initial.positive initial.incrementBound⟩

theorem nativeGraphGCIteratorRowRun_normal_exhaustion_post
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some false) slots reads costs creationEvents)
    {afterHeap : NativeWordHeap} {exitEvents : List NativeOwnedMemoryEvent}
    (exit : NativeGCIteratorNormalExhaustionRun after.allocations after.heap iterator object count afterHeap exitEvents) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAfterRegistry after afterHeap) result ∧ afterHeap object = some count ∧
      NativeObjectHeaderWords afterHeap iterator 1 type ∧
      ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ nativeGCAllocationBuffer gcBase 6 ∈ after.allocations ∧
        NativeGCIteratorProtected scratch after gcBase ∧ afterHeap gcBase = some initial.head ∧ 0 < initial.head := by
  have completed := nativeGraphGCIteratorRowRun_completed_post initial dummyPositive reference row
  have post := nativeGraphGCIteratorRowRun_post initial dummyPositive reference row
  obtain ⟨gcBase, sameIterator, live, owned, protectedGC, header, observed, tracked, headPositive⟩ := post.2.2.2 iterator rfl
  cases exit with
  | finish detached referenceRun =>
    have ready := nativeReferenceCountRun_registry_ready dummy objectValue scratch hash after result (post.2.2.1 rfl) object table state completed.1.present referenceRun
    have regions := protectedGC object table state completed.1.present
    have referenceHeaderSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object) (nativeGCIterator_header_subview gcBase) regions.1
    have referencePrefixSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object) (nativeGCPrefixBuffer_allocation_subview gcBase 6) regions.1
    have finalHeader : NativeObjectHeaderWords afterHeap iterator 1 type := by
      rw [sameIterator] at header ⊢
      exact ⟨(nativeReferenceCountRun_frame _ _ object referenceRun _ referenceHeaderSeparate _ (nativeWordAddress_member _ 0 (by change 0 < 2; decide))).trans header.1,
        (nativeReferenceCountRun_frame _ _ object referenceRun _ referenceHeaderSeparate _ (nativeWordAddress_member _ 1 (by change 1 < 2; decide))).trans header.2⟩
    have retained := (nativeReferenceCountRun_frame _ _ object referenceRun _ referencePrefixSeparate gcBase
      (nativeWordAddress_member _ 0 (by change 0 < 2; decide))).trans tracked
    exact ⟨ready, by simpa [nativeReferenceCountResult] using (nativeReferenceCountRun_result _ _ object referenceRun).1,
      finalHeader, gcBase, sameIterator, live, protectedGC, retained, headPositive⟩

end LNF.Reducible
