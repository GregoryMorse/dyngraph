module

public import LNF.Reducible.SourceNativeGCTrackedNeighbors
import LNF.NativeGCUntrackByte

public section

/-! Literal setiter_dealloc prefix: public untrack BEFORE conditional
XDECREF(si_set). Current links/pointer/count come from SAME creation/row/caller.
Numeric callback address binding and following GC_Del/free remain separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeGCIteratorDestructorPrefixRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object count : Nat) :
    Bool → NativeWordHeap → List NativeOwnedMemoryEvent → Prop where
  | normal {untracked : NativeWordHeap} {untrackEvents : List NativeOwnedMemoryEvent} :
      NativeGCUntrackRun allocations heap (iterator - 16) untracked untrackEvents →
      NativeOwnedWordRead allocations untracked (nativeSetIteratorBuffer iterator) 2 0 →
      NativeGCIteratorDestructorPrefixRun allocations heap iterator object count false untracked
        (untrackEvents ++ [.read (nativeSetIteratorBuffer iterator) 2 0])
  | early {untracked after : NativeWordHeap} {untrackEvents referenceEvents : List NativeOwnedMemoryEvent} :
      NativeGCUntrackRun allocations heap (iterator - 16) untracked untrackEvents →
      NativeOwnedWordRead allocations untracked (nativeSetIteratorBuffer iterator) 2 object → 0 < object →
      NativeReferenceCountRun allocations untracked object false (count + 1) after false referenceEvents →
      NativeGCIteratorDestructorPrefixRun allocations heap iterator object count true after
        (untrackEvents ++ .read (nativeSetIteratorBuffer iterator) 2 object :: referenceEvents)

variable {dummy : Nat} {objectValue : Nat → V} {scratch : Nat} {hash : V → Int}
variable {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {object table count type destructor tstate interpGCOffset : Nat}
variable {state : SourceSetStoredState V} {source : V} {identity iterator slots : Nat} {fields : NativeSetIteratorFields} {failed : Bool}
variable {malloc : V → NativeSetReceiverState V → Nat → Option Nat} {gcMalloc : NativeSetRegistry V → Nat → Option Nat}
variable {addresses : NativeGCControlAddresses} {values : NativeGCControlValues} {events : List (SourceGraphSetEvent V)}
variable {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {creationEvents : List NativeByteMemoryEvent}

theorem nativeGraphGCIteratorRowRun_untrack_client_frames
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents)
    {callerHeap untrackedHeap : NativeWordHeap} {callerEvents untrackEvents : List NativeOwnedMemoryEvent}
    (caller : NativeGCIteratorCallerHandoffRun after.allocations after.heap iterator object count type destructor failed callerHeap callerEvents)
    (untrack : NativeGCUntrackRun after.allocations callerHeap (iterator - 16) untrackedHeap untrackEvents) :
    (∀ address, NativeWordMember (nativeSetIteratorBuffer iterator) address → untrackedHeap address = callerHeap address) ∧
      (∀ address, NativeWordMember (nativeSetObjectBuffer object) address → untrackedHeap address = callerHeap address) := by
  obtain ⟨gcBase, sameIterator, live, words, headWord, headOwned, lastOwned, headWhole, lastWhole, headProtected, lastProtected, headPositive⟩ :=
    nativeGraphGCIteratorRowRun_caller_neighbors initial dummyPositive reference row caller
  have fromObject : iterator - 16 = gcBase := by rw [sameIterator]; exact nativeGCObjectAddress_prefix gcBase
  rw [fromObject] at untrack
  have lastValid := nativeWordOwns_valid registry.allocations initial.ready.allocations _ initial.lastOwned
  have lastBound : initial.last < 2 ^ 64 := by have wide := lastValid.2.2; change initial.last + 16 < 2 ^ 64 at wide; omega
  have lastAligned : initial.last % 4 = 0 := by have aligned := lastValid.2.1; change initial.last % 8 = 0 at aligned; omega
  have masked := nativeGCPreviousAddress_aligned initial.last lastBound lastAligned
  have completed := nativeGraphGCIteratorRowRun_completed_post initial dummyPositive reference row
  have post := nativeGraphGCIteratorRowRun_post initial dummyPositive reference row
  obtain ⟨otherBase, otherIterator, gcLive, owned, protectedGC, header, held, tracked, positive⟩ := post.2.2.2 iterator rfl
  have sameBase : otherBase = gcBase := by unfold nativeGCObjectAddress at sameIterator otherIterator; omega
  subst otherBase
  have fixed : ∀ next previous, NativeGCWords callerHeap gcBase next previous → next = initial.head ∧ previous = initial.last := by
    intro next previous current
    exact ⟨Option.some.inj (current.1.symm.trans words.1), Option.some.inj (current.2.symm.trans words.2)⟩
  have nodeIterator : NativeWordBuffersDisjoint (nativeGCPrefixBuffer gcBase) (nativeSetIteratorBuffer iterator) := by
    rw [sameIterator]; exact nativeGCPrefix_object_disjoint gcBase 6
  have headIterator : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.head) (nativeSetIteratorBuffer iterator) := by
    rw [sameIterator]; exact nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeGCIterator_allocation_subview gcBase) headWhole
  have lastIterator : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) (nativeSetIteratorBuffer iterator) := by
    rw [sameIterator]; exact nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeGCIterator_allocation_subview gcBase) lastWhole
  constructor
  · exact nativeGCUntrackRun_frame after.allocations callerHeap gcBase untrack _ nodeIterator (by
      intro next previous current nonzero
      obtain ⟨rfl, rfl⟩ := fixed next previous current
      rw [masked]
      exact ⟨lastIterator, headIterator⟩)
  · have nodeObject := nativeWordSubview_disjoint _ _ _ _ (nativeGCPrefixBuffer_allocation_subview gcBase 6) (nativeWordSubview_refl _)
      (protectedGC object table state completed.1.present).1.symm
    exact nativeGCUntrackRun_frame after.allocations callerHeap gcBase untrack _ nodeObject (by
      intro next previous current nonzero
      obtain ⟨rfl, rfl⟩ := fixed next previous current
      rw [masked]
      exact ⟨(lastProtected object table state completed.1.present).1.symm, (headProtected object table state completed.1.present).1.symm⟩)

theorem nativeGraphGCIteratorRowRun_destructor_prefix_exists
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (descriptor : NativeGCIteratorDeallocatorFields scratch registry type destructor initial.head initial.last)
    (neighborRanges : initial.last = initial.head ∨ NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) (nativeGCPrefixBuffer initial.head))
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents)
    {callerHeap : NativeWordHeap} {callerEvents : List NativeOwnedMemoryEvent}
    (caller : NativeGCIteratorCallerHandoffRun after.allocations after.heap iterator object count type destructor failed callerHeap callerEvents) :
    ∃ finalHeap destructorEvents, NativeGCIteratorDestructorPrefixRun after.allocations callerHeap iterator object count failed finalHeap destructorEvents := by
  obtain ⟨gcBase, untrackedHeap, untrackEvents, sameIterator, untrack⟩ := nativeGraphGCIteratorRowRun_caller_untrack_exists initial neighborRanges dummyPositive reference row caller
  have fromObject : iterator - 16 = gcBase := by rw [sameIterator]; exact nativeGCObjectAddress_prefix gcBase
  rw [← fromObject] at untrack
  have frames := nativeGraphGCIteratorRowRun_untrack_client_frames initial dummyPositive reference row caller untrack
  have callerPost := nativeGraphGCIteratorRowRun_caller_handoff_post initial descriptor dummyPositive reference row caller
  have completed := nativeGraphGCIteratorRowRun_completed_post initial dummyPositive reference row
  have pointer : untrackedHeap (iterator + 16) = some (if failed then object else 0) :=
    (frames.1 _ (nativeWordAddress_member _ 2 (by change 2 < 6; decide))).trans callerPost.2.2.1
  have countWord : untrackedHeap object = some (if failed then count + 1 else count) :=
    (frames.2 _ (nativeWordAddress_member _ 0 (by change 0 < 25; decide))).trans callerPost.2.1
  have referenceOwned := nativeWordOwns_subview after.allocations _ _ completed.2.2.storage.1 (nativeReferenceCountBuffer_set_subview object)
  cases failed with
  | false => exact ⟨untrackedHeap, _, .normal untrack ⟨completed.1.owned, by change 2 < 6; decide, pointer⟩⟩
  | true =>
    have decref := nativeReferenceCountRun_exists after.allocations untrackedHeap object (count + 1) referenceOwned countWord (by omega) initial.incrementBound false (by intro impossible; cases impossible)
    have notLast : count + 1 ≠ 1 := by have positive := initial.positive; omega
    have referenceRun : NativeReferenceCountRun after.allocations untrackedHeap object false (count + 1) (nativeWordStore untrackedHeap object count) false
        [.read (nativeReferenceCountBuffer object) 0 (count + 1), .write (.store (nativeReferenceCountBuffer object) 0 count)] := by
      simpa [nativeReferenceCountResult, notLast, Nat.ne_of_gt initial.positive] using decref
    have objectPositive := (nativeWordOwns_valid registry.allocations initial.ready.allocations _ (initial.ready.receivers.fields object table state initial.present).storage.1).1
    exact ⟨_, _, .early untrack ⟨completed.1.owned, by change 2 < 6; decide, pointer⟩ objectPositive referenceRun⟩

theorem nativeGCIteratorDestructorPrefixRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object count : Nat)
    {failed : Bool} {afterHeap : NativeWordHeap} {destructorEvents : List NativeOwnedMemoryEvent}
    (run : NativeGCIteratorDestructorPrefixRun allocations heap iterator object count failed afterHeap destructorEvents) :
    NativeOwnedMemoryRun allocations destructorEvents heap afterHeap ∧ NativeScalarWordTrace destructorEvents ∧
      (destructorEvents.length = (if failed then 4 else 2) ∨ destructorEvents.length = (if failed then 12 else 10)) := by
  cases run with
  | normal untrack read =>
    have memory := nativeGCUntrackRun_memory allocations heap (iterator - 16) untrack
    exact ⟨nativeOwnedMemoryRun_append allocations memory.1 (.next (.read read) (.done _)),
      nativeScalarWordTrace_append _ _ (nativeGCUntrackRun_scalar allocations heap (iterator - 16) untrack) (by simp [NativeScalarWordTrace, nativeScalarWordEventByte]),
      by simp only [List.length_append, List.length_cons, List.length_nil, Bool.false_eq_true, ite_false]; rcases memory.2 with one | nine <;> omega⟩
  | early untrack read objectPositive referenceRun =>
    have memory := nativeGCUntrackRun_memory allocations heap (iterator - 16) untrack
    have referenceResult := nativeReferenceCountRun_result allocations _ object referenceRun
    exact ⟨nativeOwnedMemoryRun_append allocations memory.1 (.next (.read read) (nativeReferenceCountRun_memory allocations _ object referenceRun)),
      nativeScalarWordTrace_append _ _ (nativeGCUntrackRun_scalar allocations heap (iterator - 16) untrack) (by
        simp only [NativeScalarWordTrace, List.forall_mem_cons]
        exact ⟨by simp [nativeScalarWordEventByte], nativeReferenceCountRun_scalar allocations _ object referenceRun⟩),
      by simp only [List.length_append, List.length_cons, ite_true]; rcases memory.2 with one | nine <;> omega⟩

theorem nativeGCIteratorDestructorPrefixRun_byte (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (iterator object count : Nat) {failed : Bool} {afterHeap : NativeWordHeap} {destructorEvents : List NativeOwnedMemoryEvent}
    (run : NativeGCIteratorDestructorPrefixRun allocations (nativeAlignedByteWordHeap heap) iterator object count failed afterHeap destructorEvents) :
    ∃ finalHeap, nativeAlignedByteWordHeap finalHeap = afterHeap ∧ NativeOwnedByteRun allocations (nativeScalarWordTraceBytes destructorEvents) heap finalHeap := by
  have memory := nativeGCIteratorDestructorPrefixRun_memory allocations _ iterator object count run
  exact nativeOwnedScalarMemoryRun_byte allocations valid memory.1 memory.2.1 heap rfl

theorem nativeGraphGCIteratorRowRun_destructor_prefix_post
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (descriptor : NativeGCIteratorDeallocatorFields scratch registry type destructor initial.head initial.last)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents)
    {callerHeap finalHeap : NativeWordHeap} {callerEvents destructorEvents : List NativeOwnedMemoryEvent}
    (caller : NativeGCIteratorCallerHandoffRun after.allocations after.heap iterator object count type destructor failed callerHeap callerEvents)
    (body : NativeGCIteratorDestructorPrefixRun after.allocations callerHeap iterator object count failed finalHeap destructorEvents) :
    finalHeap object = some count ∧ NativeObjectHeaderWords finalHeap iterator 0 type ∧
      destructorEvents.length = (if failed then 12 else 10) ∧
      ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ nativeGCAllocationBuffer gcBase 6 ∈ after.allocations ∧ finalHeap gcBase = some 0 := by
  have callerPost := nativeGraphGCIteratorRowRun_caller_handoff_post initial descriptor dummyPositive reference row caller
  obtain ⟨gcBase, sameIterator, live, words, headWord, headOwned, lastOwned, headWhole, lastWhole, headProtected, lastProtected, headPositive⟩ :=
    nativeGraphGCIteratorRowRun_caller_neighbors initial dummyPositive reference row caller
  have fromObject : iterator - 16 = gcBase := by rw [sameIterator]; exact nativeGCObjectAddress_prefix gcBase
  have callerTracked : callerHeap (iterator - 16) = some initial.head := by rw [fromObject]; exact words.1
  have completed := nativeGraphGCIteratorRowRun_completed_post initial dummyPositive reference row
  have post := nativeGraphGCIteratorRowRun_post initial dummyPositive reference row
  obtain ⟨otherBase, otherIterator, gcLive, owned, protectedGC, header, held, tracked, positive⟩ := post.2.2.2 iterator rfl
  have sameBase : otherBase = gcBase := by unfold nativeGCObjectAddress at sameIterator otherIterator; omega
  subst otherBase
  have clientSeparate := (completed.1.protectedIterator object table state completed.1.present).1
  change object + 200 ≤ iterator ∨ iterator + 48 ≤ object at clientSeparate
  have wholeSeparate := (protectedGC object table state completed.1.present).1
  change object + 200 ≤ gcBase ∨ gcBase + 64 ≤ object at wholeSeparate
  cases body with
  | normal untrack read =>
    have frames := nativeGraphGCIteratorRowRun_untrack_client_frames initial dummyPositive reference row caller untrack
    have length := nativeGCUntrackRun_tracked_length after.allocations callerHeap (iterator - 16) initial.head untrack callerTracked headPositive
    exact ⟨(frames.2 _ (nativeWordAddress_member _ 0 (by change 0 < 25; decide))).trans callerPost.2.1,
      ⟨(frames.1 _ (nativeWordAddress_member _ 0 (by change 0 < 6; decide))).trans callerPost.1.1,
        (frames.1 _ (nativeWordAddress_member _ 1 (by change 1 < 6; decide))).trans callerPost.1.2⟩,
      by simp only [List.length_append, List.length_cons, List.length_nil, Bool.false_eq_true, ite_false]; omega,
      gcBase, sameIterator, live, by rw [← fromObject]; exact nativeGCUntrackRun_result _ _ _ untrack⟩
  | early untrack read objectPositive referenceRun =>
    have frames := nativeGraphGCIteratorRowRun_untrack_client_frames initial dummyPositive reference row caller untrack
    have length := nativeGCUntrackRun_tracked_length after.allocations callerHeap (iterator - 16) initial.head untrack callerTracked headPositive
    have referenceResult := nativeReferenceCountRun_result after.allocations _ object referenceRun
    have zero := nativeGCUntrackRun_result after.allocations callerHeap (iterator - 16) untrack
    rw [fromObject] at zero
    exact ⟨by simpa [nativeReferenceCountResult] using referenceResult.1,
      ⟨(nativeReferenceCountRun_outside after.allocations _ object referenceRun iterator (by omega)).trans
          ((frames.1 _ (nativeWordAddress_member _ 0 (by change 0 < 6; decide))).trans callerPost.1.1),
        (nativeReferenceCountRun_outside after.allocations _ object referenceRun (iterator + 8) (by omega)).trans
          ((frames.1 _ (nativeWordAddress_member _ 1 (by change 1 < 6; decide))).trans callerPost.1.2)⟩,
      by simp only [List.length_append, List.length_cons, ite_true]; omega,
      gcBase, sameIterator, live, (nativeReferenceCountRun_outside after.allocations _ object referenceRun gcBase (by omega)).trans zero⟩

theorem nativeGraphGCIteratorRowRun_caller_destructor_scalar_prefix
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (descriptor : NativeGCIteratorDeallocatorFields scratch registry type destructor initial.head initial.last)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents)
    {callerHeap finalHeap : NativeWordHeap} {callerEvents destructorEvents : List NativeOwnedMemoryEvent}
    (caller : NativeGCIteratorCallerHandoffRun after.allocations after.heap iterator object count type destructor failed callerHeap callerEvents)
    (body : NativeGCIteratorDestructorPrefixRun after.allocations callerHeap iterator object count failed finalHeap destructorEvents)
    (phaseHeap : NativeByteHeap) (matching : after.heap = nativeAlignedByteWordHeap phaseHeap) :
    ∃ finalByteHeap, nativeAlignedByteWordHeap finalByteHeap = finalHeap ∧
      NativeOwnedByteRun after.allocations (nativeScalarWordTraceBytes (callerEvents ++ destructorEvents)) phaseHeap finalByteHeap ∧
      (nativeScalarWordTraceBytes (callerEvents ++ destructorEvents)).length = 16 := by
  have callerMemory := nativeGCIteratorCallerHandoffRun_memory after.allocations after.heap iterator object count type destructor caller
  have bodyMemory := nativeGCIteratorDestructorPrefixRun_memory after.allocations callerHeap iterator object count body
  have bodyPost := nativeGraphGCIteratorRowRun_destructor_prefix_post initial descriptor dummyPositive reference row caller body
  have memory := nativeOwnedMemoryRun_append after.allocations callerMemory.2.1 bodyMemory.1
  have scalar := nativeScalarWordTrace_append _ _ callerMemory.2.2.2 bodyMemory.2.1
  have valid := (nativeGraphGCIteratorRowRun_completed_post initial dummyPositive reference row).2.2.allocationsValid
  obtain ⟨finalByteHeap, finalMatching, actual⟩ := nativeOwnedScalarMemoryRun_byte after.allocations valid memory scalar phaseHeap matching
  refine ⟨finalByteHeap, finalMatching, actual, ?_⟩
  rw [nativeScalarWordTraceBytes_length _ scalar, List.length_append, callerMemory.2.2.1, bodyPost.2.2.1]
  cases failed <;> decide

end LNF.Reducible
