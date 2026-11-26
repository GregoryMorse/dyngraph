module

public import LNF.Reducible.SourceNativeGraphGCIteratorHandoff
import LNF.NativeGCUntrackByte
import LNF.Reducible.SourceNativeGraphGCIteratorReferenceFrame

public section

/-! Fresh zero-prefix tracking derives current neighbor words. These initial
physical views will be carried through the SAME row and caller decrement. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGCTrackRun_fresh_links (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase head last : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeGCTrackRun allocations heap gcBase head after events)
    (zero : NativeGCWords heap gcBase 0 0) (tail : heap (head + 8) = some last)
    (gcBound : gcBase < 2 ^ 64) (headBound : head < 2 ^ 64) (lastBound : last < 2 ^ 64)
    (headSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer head) (nativeGCPrefixBuffer gcBase))
    (lastSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer last) (nativeGCPrefixBuffer gcBase)) :
    NativeGCWords after gcBase head last ∧ after (head + 8) = some gcBase := by
  cases run with
  | track actualLast previous untracked notCollecting aligned headRead lastOwned previousRead =>
    have sameLast := Option.some.inj (headRead.observed.symm.trans tail)
    subst actualLast
    have zeroPrevious := (nativeWordStore_frame heap _ _ lastSeparate 0 (by change 0 < 2; decide) gcBase _
      (nativeWordAddress_member _ 1 (by change 1 < 2; decide))).trans zero.2
    have samePrevious := Option.some.inj (previousRead.observed.symm.trans zeroPrevious)
    subst previous
    constructor
    · constructor
      · exact (nativeWordStore_frame _ _ _ headSeparate 1 (by change 1 < 2; decide) gcBase gcBase
          (nativeWordAddress_member _ 0 (by change 0 < 2; decide))).trans (by simp [nativeWordStore_self, Nat.mod_eq_of_lt headBound])
      · exact (nativeWordStore_frame _ _ _ headSeparate 1 (by change 1 < 2; decide) gcBase (gcBase + 8)
          (nativeWordAddress_member _ 1 (by change 1 < 2; decide))).trans
          ((nativeWordStore_other _ gcBase (gcBase + 8) head (by omega)).trans (by simp [nativeWordStore_self, Nat.mod_eq_of_lt lastBound]))
    · exact (nativeWordStore_self _ _ _).trans (congrArg some (Nat.mod_eq_of_lt gcBound))

variable {dummy : Nat} {objectValue : Nat → V} {scratch : Nat} {hash : V → Int}
variable {registry after : NativeSetRegistry V} {graph : SourceGraphSetState V} {object table count type tstate interpGCOffset : Nat}
variable {state : SourceSetStoredState V} {gcMalloc : NativeSetRegistry V → Nat → Option Nat}
variable {addresses : NativeGCControlAddresses} {values : NativeGCControlValues} {iterator : Nat} {creationEvents : List NativeByteMemoryEvent}

theorem nativeGCIteratorInitial_tracked_neighbors
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    {afterHeap : NativeByteHeap}
    (run : NativeGCIteratorByteTrackRun gcMalloc addresses values object state.metadata.used count type tstate interpGCOffset registry initial.heap (.tracked iterator) after afterHeap creationEvents) :
    ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ NativeGCWords after.heap gcBase initial.head initial.last ∧
      after.heap (initial.head + 8) = some gcBase ∧ NativeWordOwns after.allocations (nativeGCPrefixBuffer initial.head) ∧
      NativeWordOwns after.allocations (nativeGCPrefixBuffer initial.last) ∧
      NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.head) (nativeGCAllocationBuffer gcBase 6) ∧
      NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) (nativeGCAllocationBuffer gcBase 6) := by
  cases run with
  | track acquire context binding track actual =>
    rename_i acquired acquiredHeap gcState currentHead acquireEvents contextEvents trackEvents
    have contextSame := nativeGCIteratorByteAcquireRun_context_unchanged gcMalloc addresses values object state.metadata.used count type tstate interpGCOffset initial.interpreter initial.head acquire
      initial.interpreterRead initial.generationRead initial.countInterpreterSeparate initial.referenceInterpreterSeparate initial.countGenerationSeparate initial.referenceGenerationSeparate context
    have sameHead := contextSame.2
    subst currentHead
    obtain ⟨gcBase, sameIterator, live, zero, owned, protectedGC⟩ := nativeGCIteratorByteAcquireRun_initialized_gc dummy objectValue scratch hash registry graph initial.ready
      gcMalloc addresses values initial.controlFields.count.owned object table count type state initial.present acquire
    obtain ⟨freshBase, sameFresh, fresh, allocations⟩ := nativeGCIteratorByteAcquireRun_initialized_fresh gcMalloc addresses values object state.metadata.used count type acquire
    have sameBase : freshBase = gcBase := by unfold nativeGCObjectAddress at sameIterator sameFresh; omega
    subst freshBase
    have referenceHeadSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object) (nativeWordSubview_refl _)
      (initial.neighbors object table state initial.present).1.1
    have headNow := nativeGCIteratorByteAcquireRun_initialized_read gcMalloc addresses values object state.metadata.used count type acquire _ 1 initial.last initial.headRead initial.countHeadSeparate referenceHeadSeparate
    have lastOwned : NativeWordOwns acquired.allocations (nativeGCPrefixBuffer initial.last) := by rw [allocations]; exact nativeWordOwns_cons _ _ _ initial.lastOwned
    have headWhole := (nativeGCIteratorFresh_view registry.allocations gcBase fresh _ initial.headRead.owned).symm
    have lastWhole := (nativeGCIteratorFresh_view registry.allocations gcBase fresh _ initial.lastOwned).symm
    have headSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeGCPrefixBuffer_allocation_subview gcBase 6) headWhole
    have lastSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeGCPrefixBuffer_allocation_subview gcBase 6) lastWhole
    have beforeReady := (nativeGCIteratorByteAcquireRun_post dummy objectValue scratch hash registry graph initial.ready initial.heap initial.byteValid gcMalloc addresses values initial.protectedCount object table count type state initial.present acquire).1
    have gcValid := nativeWordOwns_valid acquired.allocations beforeReady.allocations _ (show NativeWordOwns acquired.allocations (nativeGCAllocationBuffer gcBase 6) from ⟨_, live, nativeWordSubview_refl _⟩)
    have headValid := nativeWordOwns_valid registry.allocations initial.ready.allocations _ initial.headRead.owned
    have lastValid := nativeWordOwns_valid registry.allocations initial.ready.allocations _ initial.lastOwned
    have gcBound : gcBase < 2 ^ 64 := by have wide := gcValid.2.2; change gcBase + 8 * (2 + 6) < 2 ^ 64 at wide; omega
    have headBound : initial.head < 2 ^ 64 := by have wide := headValid.2.2; change initial.head + 16 < 2 ^ 64 at wide; omega
    have lastBound : initial.last < 2 ^ 64 := by have wide := lastValid.2.2; change initial.last + 16 < 2 ^ 64 at wide; omega
    have fromObject : iterator - 16 = gcBase := by rw [sameIterator]; exact nativeGCObjectAddress_prefix gcBase
    rw [fromObject] at track
    have links := nativeGCTrackRun_fresh_links acquired.allocations acquired.heap gcBase initial.head initial.last track zero headNow.observed gcBound headBound lastBound headSeparate lastSeparate
    exact ⟨gcBase, sameIterator, links.1, links.2, headNow.owned, lastOwned, headWhole, lastWhole⟩

variable {source : V} {identity slots : Nat} {malloc : V → NativeSetReceiverState V → Nat → Option Nat}
variable {result : SourceGraphSetState V} {fields : NativeSetIteratorFields} {failed : Bool} {events : List (SourceGraphSetEvent V)}
variable {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}

theorem nativeGraphGCIteratorRowRun_tracked_neighbors
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (run : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents) :
    ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ NativeGCWords after.heap gcBase initial.head initial.last ∧
      after.heap (initial.head + 8) = some gcBase ∧ NativeWordOwns after.allocations (nativeGCPrefixBuffer initial.head) ∧
      NativeWordOwns after.allocations (nativeGCPrefixBuffer initial.last) ∧
      NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.head) (nativeGCAllocationBuffer gcBase 6) ∧
      NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) (nativeGCAllocationBuffer gcBase 6) ∧
      NativeSetRegistryViewProtected scratch after (nativeGCPrefixBuffer initial.head) ∧
      NativeSetRegistryViewProtected scratch after (nativeGCPrefixBuffer initial.last) := by
  cases run with
  | completed creation row =>
    rename_i created createdHeap
    obtain ⟨gcBase, sameIterator, words, headWord, headOwned, lastOwned, headWhole, lastWhole⟩ := nativeGCIteratorInitial_tracked_neighbors initial creation
    have records := (nativeGCIteratorInitial_prefix initial creation).2.1
    have headProtected : NativeSetRegistryViewProtected scratch created (nativeGCPrefixBuffer initial.head) := by
      intro peer peerTable peerState present
      rw [records] at present
      exact (initial.neighbors peer peerTable peerState present).1
    have lastProtected : NativeSetRegistryViewProtected scratch created (nativeGCPrefixBuffer initial.last) := by
      intro peer peerTable peerState present
      rw [records] at present
      exact (initial.neighbors peer peerTable peerState present).2 initial.last initial.headRead.observed
    have headIterator : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeGCPrefixBuffer initial.head) := by
      rw [sameIterator]
      exact nativeWordSubview_disjoint _ _ _ _ (nativeGCIterator_allocation_subview gcBase) (nativeWordSubview_refl _) headWhole.symm
    have lastIterator : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeGCPrefixBuffer initial.last) := by
      rw [sameIterator]
      exact nativeWordSubview_disjoint _ _ _ _ (nativeGCIterator_allocation_subview gcBase) (nativeWordSubview_refl _) lastWhole.symm
    have headFrame := nativeGraphIteratorRowRun_view_frame dummy objectValue scratch hash source identity malloc iterator object table state row _ (by change 0 < 2; decide) headIterator headOwned headProtected
    have lastFrame := nativeGraphIteratorRowRun_view_frame dummy objectValue scratch hash source identity malloc iterator object table state row _ (by change 0 < 2; decide) lastIterator lastOwned lastProtected
    have post := nativeGCIteratorInitial_tracked_post initial creation
    obtain ⟨otherBase, otherIterator, live, owned, protectedGC, tracked, headPositive⟩ := post.2.2.2.2
    have sameBase : otherBase = gcBase := by unfold nativeGCObjectAddress at sameIterator otherIterator; omega
    subst otherBase
    have gcRow := row
    rw [sameIterator] at gcRow
    have gcFrame := nativeGraphIteratorGCRowRun_prefix_frame dummy objectValue scratch hash source identity malloc gcBase object table state gcRow live protectedGC
    exact ⟨gcBase, sameIterator,
      ⟨(gcFrame gcBase (nativeWordAddress_member _ 0 (by change 0 < 2; decide))).trans words.1,
        (gcFrame (gcBase + 8) (nativeWordAddress_member _ 1 (by change 1 < 2; decide))).trans words.2⟩,
      (headFrame.2.2 _ (nativeWordAddress_member _ 1 (by change 1 < 2; decide))).trans headWord,
      headFrame.1, lastFrame.1, headWhole, lastWhole, headFrame.2.1, lastFrame.2.1⟩

variable {destructor : Nat}

theorem nativeGraphGCIteratorRowRun_caller_neighbors
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents)
    {callerHeap : NativeWordHeap} {callerEvents : List NativeOwnedMemoryEvent}
    (caller : NativeGCIteratorCallerHandoffRun after.allocations after.heap iterator object count type destructor failed callerHeap callerEvents) :
    ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ nativeGCAllocationBuffer gcBase 6 ∈ after.allocations ∧
      NativeGCWords callerHeap gcBase initial.head initial.last ∧ callerHeap (initial.head + 8) = some gcBase ∧
      NativeWordOwns after.allocations (nativeGCPrefixBuffer initial.head) ∧ NativeWordOwns after.allocations (nativeGCPrefixBuffer initial.last) ∧
      NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.head) (nativeGCAllocationBuffer gcBase 6) ∧
      NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) (nativeGCAllocationBuffer gcBase 6) ∧
      NativeSetRegistryViewProtected scratch after (nativeGCPrefixBuffer initial.head) ∧
      NativeSetRegistryViewProtected scratch after (nativeGCPrefixBuffer initial.last) ∧ 0 < initial.head := by
  obtain ⟨gcBase, sameIterator, words, headWord, headOwned, lastOwned, headWhole, lastWhole, headProtected, lastProtected⟩ := nativeGraphGCIteratorRowRun_tracked_neighbors initial row
  have completed := nativeGraphGCIteratorRowRun_completed_post initial dummyPositive reference row
  have post := nativeGraphGCIteratorRowRun_post initial dummyPositive reference row
  obtain ⟨otherBase, otherIterator, live, owned, protectedGC, header, held, tracked, headPositive⟩ := post.2.2.2 iterator rfl
  have sameBase : otherBase = gcBase := by unfold nativeGCObjectAddress at sameIterator otherIterator; omega
  subst otherBase
  have headClient := (headProtected object table state completed.1.present).1
  have gcClient := (protectedGC object table state completed.1.present).1
  have headRange := headWhole
  change object + 200 ≤ initial.head ∨ initial.head + 16 ≤ object at headClient
  change object + 200 ≤ gcBase ∨ gcBase + 64 ≤ object at gcClient
  change initial.head + 16 ≤ gcBase ∨ gcBase + 64 ≤ initial.head at headRange
  have gcAddress : iterator = gcBase + 16 := sameIterator
  exact ⟨gcBase, sameIterator, live,
    ⟨(nativeGCIteratorCallerHandoffRun_outside after.allocations after.heap iterator object count type destructor caller gcBase (by omega) (by omega)).trans words.1,
      (nativeGCIteratorCallerHandoffRun_outside after.allocations after.heap iterator object count type destructor caller (gcBase + 8) (by omega) (by omega)).trans words.2⟩,
    (nativeGCIteratorCallerHandoffRun_outside after.allocations after.heap iterator object count type destructor caller (initial.head + 8) (by omega) (by omega)).trans headWord,
    headOwned, lastOwned, headWhole, lastWhole, headProtected, lastProtected, headPositive⟩

theorem nativeGraphGCIteratorRowRun_caller_untrack_exists
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (neighborRanges : initial.last = initial.head ∨ NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) (nativeGCPrefixBuffer initial.head))
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents)
    {callerHeap : NativeWordHeap} {callerEvents : List NativeOwnedMemoryEvent}
    (caller : NativeGCIteratorCallerHandoffRun after.allocations after.heap iterator object count type destructor failed callerHeap callerEvents) :
    ∃ gcBase untrackedHeap untrackEvents, iterator = nativeGCObjectAddress gcBase ∧
      NativeGCUntrackRun after.allocations callerHeap gcBase untrackedHeap untrackEvents := by
  obtain ⟨gcBase, sameIterator, live, words, headWord, headOwned, lastOwned, headWhole, lastWhole, headProtected, lastProtected, headPositive⟩ :=
    nativeGraphGCIteratorRowRun_caller_neighbors initial dummyPositive reference row caller
  have lastValid := nativeWordOwns_valid registry.allocations initial.ready.allocations _ initial.lastOwned
  have lastBound : initial.last < 2 ^ 64 := by have wide := lastValid.2.2; change initial.last + 16 < 2 ^ 64 at wide; omega
  have lastAligned : initial.last % 4 = 0 := by have aligned := lastValid.2.1; change initial.last % 8 = 0 at aligned; omega
  have masked := nativeGCPreviousAddress_aligned initial.last lastBound lastAligned
  have prefixOwned := nativeWordOwns_subview after.allocations _ _ (show NativeWordOwns after.allocations (nativeGCAllocationBuffer gcBase 6) from ⟨_, live, nativeWordSubview_refl _⟩)
    (nativeGCPrefixBuffer_allocation_subview gcBase 6)
  obtain ⟨untrackedHeap, untrackEvents, actual⟩ := nativeGCUntrackRun_exists after.allocations callerHeap gcBase initial.head initial.last prefixOwned words (by
    intro positive
    rw [masked]
    exact ⟨gcBase, lastOwned, headOwned, headWord,
      nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeGCPrefixBuffer_allocation_subview gcBase 6) lastWhole,
      nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeGCPrefixBuffer_allocation_subview gcBase 6) headWhole, neighborRanges⟩)
  exact ⟨gcBase, untrackedHeap, untrackEvents, sameIterator, actual⟩

end LNF.Reducible
