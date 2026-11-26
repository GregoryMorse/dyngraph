module

public import LNF.Reducible.SourceNativeGCCountWordView
import LNF.NativeBytePartialWord
import LNF.NativeGCUntrackByte

public section

/-! The INITIAL initialized generation-count cover survives the SAME row,
caller and selected destructor. Its four bytes are recovered from projections;
no desired final count observation is an input. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeReferenceDeallocatorHandoffRun_view_frame (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object type destructor : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeReferenceDeallocatorHandoffRun allocations heap object type destructor after events)
    (view : NativeWordBuffer) (separate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) view)
    (address : Nat) (member : NativeWordMember view address) : after address = heap address := by
  cases run with
  | handoff reference loads => exact nativeReferenceCountRun_frame allocations heap object reference view separate address member

theorem nativeGCIteratorCallerHandoffRun_view_frame (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object count type destructor : Nat)
    {failed : Bool} {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeGCIteratorCallerHandoffRun allocations heap iterator object count type destructor failed after events)
    (view : NativeWordBuffer) (iteratorSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer iterator) view)
    (objectSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) view)
    (address : Nat) (member : NativeWordMember view address) : after address = heap address := by
  cases run with
  | early handoff => exact nativeReferenceDeallocatorHandoffRun_view_frame allocations heap iterator type destructor handoff view iteratorSeparate address member
  | normal exit handoff =>
    cases exit with
    | finish detached reference =>
      exact (nativeReferenceDeallocatorHandoffRun_view_frame allocations _ iterator type destructor handoff view iteratorSeparate address member).trans
        (nativeReferenceCountRun_frame allocations heap object reference view objectSeparate address member)

theorem nativeGCIteratorDestructorPrefixRun_view_frame (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object count : Nat)
    {failed : Bool} {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeGCIteratorDestructorPrefixRun allocations heap iterator object count failed after events)
    (view : NativeWordBuffer) (nodeSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer (iterator - 16)) view)
    (neighbors : ∀ next previous, NativeGCWords heap (iterator - 16) next previous → next ≠ 0 →
      NativeWordBuffersDisjoint (nativeGCPrefixBuffer (nativeGCPreviousAddress previous)) view ∧ NativeWordBuffersDisjoint (nativeGCPrefixBuffer next) view)
    (objectSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) view)
    (address : Nat) (member : NativeWordMember view address) : after address = heap address := by
  cases run with
  | normal untrack read => exact nativeGCUntrackRun_frame allocations heap (iterator - 16) untrack view nodeSeparate neighbors address member
  | early untrack read objectPositive reference =>
    exact (nativeReferenceCountRun_frame allocations _ object reference view objectSeparate address member).trans
      (nativeGCUntrackRun_frame allocations heap (iterator - 16) untrack view nodeSeparate neighbors address member)

variable {dummy : Nat} {objectValue : Nat → V} {scratch : Nat} {hash : V → Int}
variable {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {object table count type tstate interpGCOffset base : Nat}
variable {state : SourceSetStoredState V} {gcMalloc : NativeSetRegistry V → Nat → Option Nat}
variable {addresses : NativeGCControlAddresses} {values : NativeGCControlValues} {iterator : Nat} {creationEvents : List NativeByteMemoryEvent}
variable {source : V} {identity slots : Nat} {malloc : V → NativeSetReceiverState V → Nat → Option Nat}
variable {fields : NativeSetIteratorFields} {failed : Bool} {events : List (SourceGraphSetEvent V)}
variable {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}

theorem nativeGraphGCIteratorRowRun_count_cover
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (view : NativeGCCountWordView scratch registry initial.heap addresses base)
    (headSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.head) ⟨base, 1⟩)
    (lastSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) ⟨base, 1⟩)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents) :
    ∃ createdHeap word, NativeByteHeapValid createdHeap ∧ nativeByteLoadLE createdHeap addresses.count 4 = some (values.count + 1) ∧
      nativeByteLoadLE createdHeap base 8 = some word ∧ NativeOwnedWordRead after.allocations after.heap ⟨base, 1⟩ 0 word ∧
      NativeSetRegistryViewProtected scratch after ⟨base, 1⟩ ∧
      ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ NativeWordBuffersDisjoint (nativeGCAllocationBuffer gcBase 6) ⟨base, 1⟩ := by
  cases row with
  | completed creation row =>
    rename_i created createdHeap
    have before := nativeGCIteratorInitial_tracked_count_cover initial view headSeparate lastSeparate creation
    obtain ⟨word, read, iteratorSeparate, protectedView, gcBase, sameIterator, wholeSeparate⟩ := before.2.2
    have frame := nativeGraphIteratorRowRun_view_frame dummy objectValue scratch hash source identity malloc iterator object table state row _ (by change 0 < 1; decide)
      iteratorSeparate read.owned protectedView
    have aligned : base % 8 = 0 := (nativeWordOwns_valid registry.allocations initial.ready.allocations _ view.owned).2.1
    have matching := (nativeGCIteratorInitial_prefix initial creation).1
    have oldWord : nativeByteLoadLE createdHeap base 8 = some word := by
      rw [← nativeAlignedByteWordHeap_at createdHeap base aligned, ← matching]
      exact read.observed
    exact ⟨createdHeap, word, before.1, before.2.1, oldWord,
      ⟨frame.1, by change 0 < 1; decide, (frame.2.2 base (nativeWordAddress_member _ 0 (by change 0 < 1; decide))).trans read.observed⟩,
      frame.2.1, gcBase, sameIterator, wholeSeparate⟩

variable {destructor : Nat}

theorem nativeGraphGCIteratorRowRun_destructor_count_cover
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (view : NativeGCCountWordView scratch registry initial.heap addresses base)
    (headSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.head) ⟨base, 1⟩)
    (lastSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) ⟨base, 1⟩)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents)
    {callerHeap finalHeap : NativeWordHeap} {callerEvents destructorEvents : List NativeOwnedMemoryEvent}
    (caller : NativeGCIteratorCallerHandoffRun after.allocations after.heap iterator object count type destructor failed callerHeap callerEvents)
    (body : NativeGCIteratorDestructorPrefixRun after.allocations callerHeap iterator object count failed finalHeap destructorEvents)
    (phaseHeap : NativeByteHeap) (valid : NativeByteHeapValid phaseHeap) (matching : finalHeap = nativeAlignedByteWordHeap phaseHeap) :
    NativeOwnedByteRead after.allocations phaseHeap addresses.count 4 (values.count + 1) ∧
      ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ NativeWordBuffersDisjoint (nativeGCAllocationBuffer gcBase 6) ⟨base, 1⟩ := by
  obtain ⟨createdHeap, word, createdValid, countWord, oldWord, read, protectedView, gcBase, sameIterator, wholeSeparate⟩ :=
    nativeGraphGCIteratorRowRun_count_cover initial view headSeparate lastSeparate row
  have completed := nativeGraphGCIteratorRowRun_completed_post initial dummyPositive reference row
  have objectSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object) (nativeWordSubview_refl _)
    (protectedView object table state completed.1.present).1
  have iteratorSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer iterator) ⟨base, 1⟩ := by
    rw [sameIterator]
    have refSubview : NativeWordSubview (nativeReferenceCountBuffer (nativeGCObjectAddress gcBase)) (nativeGCAllocationBuffer gcBase 6) :=
      ⟨2, rfl, by change 2 + 1 ≤ 2 + 6; decide⟩
    exact nativeWordSubview_disjoint _ _ _ _ refSubview (nativeWordSubview_refl _) wholeSeparate
  have callerFrame := nativeGCIteratorCallerHandoffRun_view_frame after.allocations after.heap iterator object count type destructor caller _ iteratorSeparate objectSeparate
  obtain ⟨otherBase, otherIterator, live, words, headWord, headOwned, lastOwned, headWhole, lastWhole, headProtected, lastProtected, headPositive⟩ :=
    nativeGraphGCIteratorRowRun_caller_neighbors initial dummyPositive reference row caller
  have sameBase : otherBase = gcBase := by unfold nativeGCObjectAddress at sameIterator otherIterator; omega
  subst otherBase
  have fromObject : iterator - 16 = gcBase := by rw [sameIterator]; exact nativeGCObjectAddress_prefix gcBase
  have nodeSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer (iterator - 16)) ⟨base, 1⟩ := by
    rw [fromObject]
    exact nativeWordSubview_disjoint _ _ _ _ (nativeGCPrefixBuffer_allocation_subview gcBase 6) (nativeWordSubview_refl _) wholeSeparate
  have lastValid := nativeWordOwns_valid registry.allocations initial.ready.allocations _ initial.lastOwned
  have lastBound : initial.last < 2 ^ 64 := by have wide := lastValid.2.2; change initial.last + 16 < 2 ^ 64 at wide; omega
  have lastAligned : initial.last % 4 = 0 := by have aligned := lastValid.2.1; change initial.last % 8 = 0 at aligned; omega
  have masked := nativeGCPreviousAddress_aligned initial.last lastBound lastAligned
  have neighbors : ∀ next previous, NativeGCWords callerHeap (iterator - 16) next previous → next ≠ 0 →
      NativeWordBuffersDisjoint (nativeGCPrefixBuffer (nativeGCPreviousAddress previous)) ⟨base, 1⟩ ∧ NativeWordBuffersDisjoint (nativeGCPrefixBuffer next) ⟨base, 1⟩ := by
    intro next previous current nonzero
    rw [fromObject] at current
    have sameNext := Option.some.inj (current.1.symm.trans words.1)
    have samePrevious := Option.some.inj (current.2.symm.trans words.2)
    subst next
    subst previous
    rw [masked]
    exact ⟨lastSeparate, headSeparate⟩
  have bodyFrame := nativeGCIteratorDestructorPrefixRun_view_frame after.allocations callerHeap iterator object count body _ nodeSeparate neighbors objectSeparate
  have newWord : finalHeap base = some word := (bodyFrame base (nativeWordAddress_member _ 0 (by change 0 < 1; decide))).trans
    ((callerFrame base (nativeWordAddress_member _ 0 (by change 0 < 1; decide))).trans read.observed)
  have aligned : base % 8 = 0 := (nativeWordOwns_valid registry.allocations initial.ready.allocations _ view.owned).2.1
  have sameWord : nativeAlignedByteWordHeap phaseHeap base = nativeAlignedByteWordHeap createdHeap base := by
    rw [← matching, newWord, nativeAlignedByteWordHeap_at createdHeap base aligned, oldWord]
  have countFrame := nativeAlignedByteWordHeap_subread_frame createdHeap phaseHeap createdValid valid base word addresses.count 4 aligned oldWord sameWord view.lower view.upper
  have ownedCover := nativeByteOwns_word_view after.allocations ⟨base, 1⟩ read.owned
  obtain ⟨owner, ownerLive, lower, upper⟩ := ownedCover
  have countOwned : NativeByteOwns after.allocations ⟨addresses.count, 4⟩ := by
    refine ⟨owner, ownerLive, ?_, ?_⟩
    · have coverLower := view.lower; change owner.base ≤ base at lower; change owner.base ≤ addresses.count; omega
    · have coverUpper := view.upper; change base + 8 ≤ owner.base + 8 * owner.words at upper; change addresses.count + 4 ≤ owner.base + 8 * owner.words; omega
  exact ⟨⟨countOwned, countFrame.trans countWord⟩, gcBase, sameIterator, wholeSeparate⟩

end LNF.Reducible
