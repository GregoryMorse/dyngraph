module

public import LNF.Reducible.SourceNativeRegistryViewFrame
public import LNF.Reducible.SourceNativeGCIteratorExhaustion

public section

/-! Old descriptor/global word views survive SAME GC creation and completed
word rows from ordinary initial physical ranges. The tracking head/tail are
actual current reads; method frames use internally derived table geometry.
Whole row byte/library/callback realization and installed binding stay open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]
variable {dummy : Nat} {objectValue : Nat → V} {scratch : Nat} {hash : V → Int}
variable {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {object table count type tstate interpGCOffset : Nat}
variable {state : SourceSetStoredState V} {source : V} {identity iterator slots : Nat} {fields : NativeSetIteratorFields} {failed : Bool}
variable {malloc : V → NativeSetReceiverState V → Nat → Option Nat} {gcMalloc : NativeSetRegistry V → Nat → Option Nat}
variable {addresses : NativeGCControlAddresses} {values : NativeGCControlValues} {events : List (SourceGraphSetEvent V)}
variable {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {creationEvents : List NativeByteMemoryEvent}

theorem nativeGCIteratorInitial_tracked_view_frame
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (view : NativeWordBuffer) (owned : NativeWordOwns registry.allocations view)
    (protectedView : NativeSetRegistryViewProtected scratch registry view)
    (countSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨view.base, 8 * view.words⟩)
    (headSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.head) view)
    (lastSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) view)
    {afterHeap : NativeByteHeap}
    (run : NativeGCIteratorByteTrackRun gcMalloc addresses values object state.metadata.used count type tstate interpGCOffset registry initial.heap (.tracked iterator) after afterHeap creationEvents) :
    NativeWordOwns after.allocations view ∧ NativeSetRegistryViewProtected scratch after view ∧
      NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) view ∧ ∀ address, NativeWordMember view address → after.heap address = registry.heap address := by
  have records := (nativeGCIteratorInitial_prefix initial run).2.1
  have protectedAfter : NativeSetRegistryViewProtected scratch after view := by
    intro peer peerTable peerState present
    rw [records] at present
    exact protectedView peer peerTable peerState present
  cases run with
  | track acquire context binding track actual =>
    rename_i acquired acquiredHeap gcState currentHead acquireEvents contextEvents trackEvents
    have contextSame := nativeGCIteratorByteAcquireRun_context_unchanged gcMalloc addresses values object state.metadata.used count type tstate interpGCOffset initial.interpreter initial.head acquire
      initial.interpreterRead initial.generationRead initial.countInterpreterSeparate initial.referenceInterpreterSeparate initial.countGenerationSeparate initial.referenceGenerationSeparate context
    have sameHead := contextSame.2
    subst currentHead
    have referenceSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object) (nativeWordSubview_refl view)
      (protectedView object table state initial.present).1
    have before := nativeGCIteratorByteAcquireRun_initialized_owned_frame gcMalloc addresses values object state.metadata.used count type acquire view owned countSeparate referenceSeparate
    obtain ⟨gcBase, sameIterator, fresh, allocations⟩ := nativeGCIteratorByteAcquireRun_initialized_fresh gcMalloc addresses values object state.metadata.used count type acquire
    have nodeSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeGCPrefixBuffer_allocation_subview gcBase 6) (nativeWordSubview_refl view)
      (nativeGCIteratorFresh_view registry.allocations gcBase fresh view owned)
    have iteratorSeparate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) view := by
      rw [sameIterator]
      exact nativeWordSubview_disjoint _ _ _ _ (nativeGCIterator_allocation_subview gcBase) (nativeWordSubview_refl view)
        (nativeGCIteratorFresh_view registry.allocations gcBase fresh view owned)
    have referenceHeadSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object) (nativeWordSubview_refl _)
      (initial.neighbors object table state initial.present).1.1
    have headNow := nativeGCIteratorByteAcquireRun_initialized_read gcMalloc addresses values object state.metadata.used count type acquire _ 1 initial.last initial.headRead initial.countHeadSeparate referenceHeadSeparate
    have currentLastSeparate : ∀ actualLast, acquired.heap (initial.head + 8) = some actualLast → NativeWordBuffersDisjoint (nativeGCPrefixBuffer actualLast) view := by
      intro actualLast found
      have sameLast := Option.some.inj (found.symm.trans headNow.observed)
      subst actualLast
      exact lastSeparate
    have fromObject : iterator - 16 = gcBase := by rw [sameIterator]; exact nativeGCObjectAddress_prefix gcBase
    rw [fromObject] at track
    exact ⟨before.1, protectedAfter, iteratorSeparate, fun address member =>
      (nativeGCTrackRun_frame acquired.allocations acquired.heap gcBase initial.head track view nodeSeparate headSeparate currentLastSeparate address member).trans (before.2 address member)⟩

theorem nativeGraphGCIteratorRowRun_view_frame
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (view : NativeWordBuffer) (owned : NativeWordOwns registry.allocations view) (positive : 0 < view.words)
    (protectedView : NativeSetRegistryViewProtected scratch registry view)
    (countSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨view.base, 8 * view.words⟩)
    (headSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.head) view)
    (lastSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) view)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents) :
    NativeWordOwns after.allocations view ∧ NativeSetRegistryViewProtected scratch after view ∧
      NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) view ∧ ∀ address, NativeWordMember view address → after.heap address = registry.heap address := by
  cases row with
  | completed creation row =>
    have before := nativeGCIteratorInitial_tracked_view_frame initial view owned protectedView countSeparate headSeparate lastSeparate creation
    have after := nativeGraphIteratorRowRun_view_frame dummy objectValue scratch hash source identity malloc iterator object table state row view positive before.2.2.1 before.1 before.2.1
    exact ⟨after.1, after.2.1, before.2.2.1, fun address member => (after.2.2 address member).trans (before.2.2.2 address member)⟩

end LNF.Reducible
