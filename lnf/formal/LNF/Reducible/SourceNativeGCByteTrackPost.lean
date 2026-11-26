module

public import LNF.Reducible.SourceNativeGCByteTrack

public section

/-! On the actual tracked outcome, original current context/tail fields and
ordinary ranges derive readiness, initialized header/payload, held set count,
whole GC owner and a positive tracked link. No global list/type/alias history,
collector, installed ABI or final field/frame certificate is an input. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGCIteratorByteTrackRun_tracked_post (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (protectedCount : NativeGCCountClientProtected scratch registry addresses)
    (countOwned : NativeByteOwns registry.allocations ⟨addresses.count, 4⟩)
    (object table count type : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (tstate interpGCOffset interpreter head last : Nat)
    (interpreterRead : NativeOwnedWordRead registry.allocations registry.heap (nativeThreadInterpreterBuffer tstate) 0 interpreter)
    (generationRead : NativeOwnedWordRead registry.allocations registry.heap (nativeGCGeneration0PointerBuffer (interpreter + interpGCOffset)) 0 head)
    (headRead : NativeOwnedWordRead registry.allocations registry.heap (nativeGCPrefixBuffer head) 1 last)
    (lastOwned : NativeWordOwns registry.allocations (nativeGCPrefixBuffer last))
    (neighbors : NativeGCTrackNeighborsProtected scratch registry head)
    (countInterpreterSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨tstate + 16, 8⟩)
    (referenceInterpreterSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) (nativeThreadInterpreterBuffer tstate))
    (countGenerationSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨interpreter + interpGCOffset + 96, 8⟩)
    (referenceGenerationSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) (nativeGCGeneration0PointerBuffer (interpreter + interpGCOffset)))
    (countHeadSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨head, 16⟩)
    {after : NativeSetRegistry V} {afterHeap : NativeByteHeap} {iterator : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorByteTrackRun malloc addresses values object state.metadata.used count type tstate interpGCOffset registry heap (.tracked iterator) after afterHeap events) :
    NativeGraphClientReady dummy objectValue scratch hash after graph ∧
      NativeSetIteratorWords after.heap iterator (nativeSetIteratorInitialFields object state.metadata.used) ∧
      after.heap object = some (count + 1) ∧ NativeObjectHeaderWords after.heap iterator 1 type ∧
      ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ nativeGCAllocationBuffer gcBase 6 ∈ after.allocations ∧
        NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator) ∧ NativeGCIteratorProtected scratch after gcBase ∧
        after.heap gcBase = some head ∧ 0 < head := by
  cases run with
  | track acquire context binding track actual =>
    rename_i acquired acquiredHeap gcState currentHead acquireEvents contextEvents trackEvents
    have contextSame := nativeGCIteratorByteAcquireRun_context_unchanged malloc addresses values object state.metadata.used count type tstate interpGCOffset interpreter head acquire
      interpreterRead generationRead countInterpreterSeparate referenceInterpreterSeparate countGenerationSeparate referenceGenerationSeparate context
    have sameHead := contextSame.2
    subst currentHead
    have post := nativeGCIteratorByteAcquireRun_post dummy objectValue scratch hash registry graph ready heap valid malloc addresses values protectedCount object table count type state present acquire
    have beforeWords := post.2.2.2.2 iterator rfl
    obtain ⟨gcBase, sameIterator, live, words, iteratorOwned, protectedGC⟩ := nativeGCIteratorByteAcquireRun_initialized_gc dummy objectValue scratch hash registry graph ready malloc addresses values countOwned object table count type state present acquire
    obtain ⟨freshBase, sameFresh, fresh, allocations⟩ := nativeGCIteratorByteAcquireRun_initialized_fresh malloc addresses values object state.metadata.used count type acquire
    have sameBase : freshBase = gcBase := by unfold nativeGCObjectAddress at sameIterator sameFresh; omega
    subst freshBase
    have fromObject : iterator - 16 = gcBase := by rw [sameIterator]; exact nativeGCObjectAddress_prefix gcBase
    rw [fromObject] at track
    have referenceHeadSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object) (nativeWordSubview_refl _)
      (neighbors object table state present).1.1
    have headNow := nativeGCIteratorByteAcquireRun_initialized_read malloc addresses values object state.metadata.used count type acquire _ 1 last headRead countHeadSeparate referenceHeadSeparate
    have neighborsNow : NativeGCTrackNeighborsProtected scratch acquired head := by
      intro peer peerTable peerState current
      have oldPresent : registry.records peer = some (peerTable, peerState) := by rw [← post.2.2.1]; exact current
      have old := neighbors peer peerTable peerState oldPresent
      refine ⟨old.1, ?_⟩
      intro actualLast found
      have sameLast := Option.some.inj (found.symm.trans headNow.observed)
      subst actualLast
      exact old.2 last headRead.observed
    have wholeHeadSeparate := (nativeGCIteratorFresh_view registry.allocations gcBase fresh _ headRead.owned).symm
    have wholeLastSeparate := (nativeGCIteratorFresh_view registry.allocations gcBase fresh _ lastOwned).symm
    have headNodeSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeGCPrefixBuffer_allocation_subview gcBase 6) wholeHeadSeparate
    have nodeIteratorSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer gcBase) (nativeSetIteratorBuffer iterator) := by
      rw [sameIterator]
      exact nativeGCPrefix_object_disjoint gcBase 6
    have headIteratorSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer head) (nativeSetIteratorBuffer iterator) := by
      rw [sameIterator]
      exact nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeGCIterator_allocation_subview gcBase) wholeHeadSeparate
    have lastIteratorSeparate : ∀ actualLast, acquired.heap (head + 8) = some actualLast → NativeWordBuffersDisjoint (nativeGCPrefixBuffer actualLast) (nativeSetIteratorBuffer iterator) := by
      intro actualLast found
      have sameLast := Option.some.inj (found.symm.trans headNow.observed)
      subst actualLast
      rw [sameIterator]
      exact nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeGCIterator_allocation_subview gcBase) wholeLastSeparate
    have iteratorFrame := nativeGCTrackRun_frame acquired.allocations acquired.heap gcBase head track _ nodeIteratorSeparate headIteratorSeparate lastIteratorSeparate
    have finalWords := nativeSetIteratorWords_frame acquired.heap _ iterator _ beforeWords.1 iteratorFrame
    have finalHeader : NativeObjectHeaderWords (nativeAlignedByteWordHeap afterHeap) iterator 1 type :=
      ⟨(iteratorFrame iterator (nativeWordAddress_member _ 0 (by change 0 < 6; decide))).trans beforeWords.2.2.1,
        (iteratorFrame (iterator + 8) (nativeWordAddress_member _ 1 (by change 1 < 6; decide))).trans beforeWords.2.2.2⟩
    have current : acquired.records object = some (table, state) := by rw [post.2.2.1]; exact present
    have node := protectedGC object table state current
    have other := neighborsNow object table state current
    have nodeReferenceSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeGCPrefixBuffer_allocation_subview gcBase 6) (nativeReferenceCountBuffer_set_subview object) node.1.symm
    have headReferenceSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeReferenceCountBuffer_set_subview object) other.1.1.symm
    have counterFrame := nativeGCTrackRun_frame acquired.allocations acquired.heap gcBase head track (nativeReferenceCountBuffer object) nodeReferenceSeparate headReferenceSeparate
      (fun actualLast found => nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeReferenceCountBuffer_set_subview object) (other.2 actualLast found).1.symm)
      object (nativeWordAddress_member _ 0 (by change 0 < 1; decide))
    have tracked := nativeGCTrackRun_tracked acquired.allocations acquired.heap gcBase head track post.1.allocations headNodeSeparate
    exact ⟨nativeGCTrackRun_registry_ready dummy objectValue scratch hash acquired graph post.1 gcBase head track protectedGC neighborsNow,
      finalWords, counterFrame.trans beforeWords.2.1, finalHeader,
      gcBase, sameIterator, live, iteratorOwned, protectedGC, tracked.1, tracked.2⟩

end LNF.Reducible
