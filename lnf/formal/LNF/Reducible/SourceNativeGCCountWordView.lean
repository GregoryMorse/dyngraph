module

public import LNF.Reducible.SourceNativeGCIteratorDestructorPrefix
import LNF.NativeBytePartialWord

public section

/-! Ordinary INITIAL initialized one-word cover of the four-byte generation
count. The count may occupy either half. Actual prologue updates derive its
new bytes; subsequent scalar/word phases frame those bytes from this cover. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure NativeGCCountWordView (scratch : Nat) (registry : NativeSetRegistry V) (heap : NativeByteHeap) (addresses : NativeGCControlAddresses) (base : Nat) where
  word : Nat
  observed : nativeByteLoadLE heap base 8 = some word
  owned : NativeWordOwns registry.allocations ⟨base, 1⟩
  lower : base ≤ addresses.count
  upper : addresses.count + 4 ≤ base + 8
  protectedView : NativeSetRegistryViewProtected scratch registry ⟨base, 1⟩

omit [DecidableEq V] in
theorem nativeGCIteratorBytePrologueRun_count_cover (scratch : Nat) (registry : NativeSetRegistry V) (heap : NativeByteHeap)
    (valid : NativeWordAllocationsValid registry.allocations) (heapValid : NativeByteHeapValid heap)
    (malloc : NativeSetRegistry V → Nat → Option Nat) (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (base : Nat)
    (view : NativeGCCountWordView scratch registry heap addresses base)
    {after : NativeSetRegistry V} {afterHeap : NativeByteHeap} {iterator : Nat} {collect : Bool} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorBytePrologueRun malloc addresses values registry heap (some iterator) after afterHeap (some collect) events) :
    NativeByteHeapValid afterHeap ∧ nativeByteLoadLE afterHeap addresses.count 4 = some (values.count + 1) ∧
      ∃ word, NativeOwnedWordRead after.allocations after.heap ⟨base, 1⟩ 0 word := by
  cases run with
  | allocated allocation control =>
    cases allocation with
    | allocated gcBase matching response fresh =>
      have oldRead : NativeOwnedByteRead registry.allocations heap base 8 view.word :=
        ⟨nativeByteOwns_word_view _ _ view.owned, view.observed⟩
      have prefixedRead := nativeGCBytePrefixHeap_old_read registry heap gcBase fresh base 8 view.word oldRead
      have prefixedValid := nativeGCBytePrefixHeap_valid heap heapValid gcBase
      have finalValid := nativeOwnedByteRun_valid _ (nativeGCAllocationControlRun_memory _ _ addresses values control) prefixedValid
      have count := (nativeGCAllocationControlRun_decision _ _ addresses values control).2.1
      have owned := nativeWordOwns_cons registry.allocations ⟨base, 1⟩ (nativeGCAllocationBuffer gcBase 6) view.owned
      have aligned : base % 8 = 0 := (nativeWordOwns_valid registry.allocations valid _ view.owned).2.1
      refine ⟨finalValid, count, ?_⟩
      cases control with
      | checked increment guard =>
        cases increment with
        | increment read bounded =>
          obtain ⟨word, observed⟩ := nativeByteStoreLE_load_initialized _ addresses.count 4 (values.count + 1) base 8 view.word prefixedRead.observed
          refine ⟨word, owned, by change 0 < 1; decide, ?_⟩
          change nativeAlignedByteWordHeap (nativeByteStoreLE (nativeGCBytePrefixHeap heap gcBase) addresses.count 4 (values.count + 1)) base = some word
          rw [nativeAlignedByteWordHeap_at _ base aligned]
          exact observed

variable {dummy : Nat} {objectValue : Nat → V} {scratch : Nat} {hash : V → Int}
variable {registry after : NativeSetRegistry V} {graph : SourceGraphSetState V} {object table count type tstate interpGCOffset base : Nat}
variable {state : SourceSetStoredState V} {gcMalloc : NativeSetRegistry V → Nat → Option Nat}
variable {addresses : NativeGCControlAddresses} {values : NativeGCControlValues} {iterator : Nat} {creationEvents : List NativeByteMemoryEvent}

theorem nativeGCIteratorByteAcquireRun_count_cover
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (view : NativeGCCountWordView scratch registry initial.heap addresses base)
    {afterHeap : NativeByteHeap}
    (run : NativeGCIteratorByteAcquireRun gcMalloc addresses values object state.metadata.used count type registry initial.heap (.fieldsInitialized iterator) after afterHeap creationEvents) :
    NativeByteHeapValid afterHeap ∧ nativeByteLoadLE afterHeap addresses.count 4 = some (values.count + 1) ∧
      ∃ word, NativeOwnedWordRead after.allocations after.heap ⟨base, 1⟩ 0 word ∧
        NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) ⟨base, 1⟩ := by
  cases run with
  | initialized prologue body actual =>
    rename_i prologueAfter prologueHeap prologueEvents bodyEvents
    have before := nativeGCIteratorBytePrologueRun_count_cover scratch registry initial.heap initial.ready.allocations initial.byteValid gcMalloc addresses values base view prologue
    obtain ⟨word, read⟩ := before.2.2
    obtain ⟨gcBase, sameIterator, fresh, allocations⟩ := nativeGCIteratorBytePrologueRun_fresh_allocation gcMalloc addresses values prologue
    have iteratorSeparate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) ⟨base, 1⟩ := by
      rw [sameIterator]
      exact nativeWordSubview_disjoint _ _ _ _ (nativeGCIterator_allocation_subview gcBase) (nativeWordSubview_refl _)
        (nativeGCIteratorFresh_view registry.allocations gcBase fresh _ view.owned)
    have referenceSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object) (nativeWordSubview_refl _)
      (view.protectedView object table state initial.present).1
    have wordFrame := nativeSetIteratorOwnedAcquireRun_frame prologueAfter.allocations prologueAfter.heap iterator object state.metadata.used count type body _ iteratorSeparate referenceSeparate
    have wordNow : NativeOwnedWordRead prologueAfter.allocations (nativeAlignedByteWordHeap afterHeap) ⟨base, 1⟩ 0 word :=
      ⟨read.owned, read.inside, (wordFrame base (nativeWordAddress_member _ 0 (by change 0 < 1; decide))).trans read.observed⟩
    have byteValid := nativeOwnedByteRun_valid prologueAfter.allocations actual before.1
    have aligned : base % 8 = 0 := (nativeWordOwns_valid registry.allocations initial.ready.allocations _ view.owned).2.1
    have prologueMatching := (nativeGCIteratorBytePrologueRun_post dummy objectValue scratch hash registry graph initial.ready initial.heap initial.byteValid gcMalloc addresses values initial.protectedCount prologue).2.1
    have oldWord : nativeByteLoadLE prologueHeap base 8 = some word := by
      rw [← nativeAlignedByteWordHeap_at prologueHeap base aligned, ← prologueMatching]
      exact read.observed
    have sameWord : nativeAlignedByteWordHeap afterHeap base = nativeAlignedByteWordHeap prologueHeap base := by
      rw [← prologueMatching]
      exact wordFrame base (nativeWordAddress_member _ 0 (by change 0 < 1; decide))
    have countFrame := nativeAlignedByteWordHeap_subread_frame prologueHeap afterHeap before.1 byteValid base word addresses.count 4 aligned oldWord sameWord view.lower view.upper
    exact ⟨byteValid, countFrame.trans before.2.1, word, wordNow, iteratorSeparate⟩

theorem nativeGCIteratorInitial_tracked_count_cover
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (view : NativeGCCountWordView scratch registry initial.heap addresses base)
    (headSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.head) ⟨base, 1⟩)
    (lastSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) ⟨base, 1⟩)
    {afterHeap : NativeByteHeap}
    (run : NativeGCIteratorByteTrackRun gcMalloc addresses values object state.metadata.used count type tstate interpGCOffset registry initial.heap (.tracked iterator) after afterHeap creationEvents) :
    NativeByteHeapValid afterHeap ∧ nativeByteLoadLE afterHeap addresses.count 4 = some (values.count + 1) ∧
      ∃ word, NativeOwnedWordRead after.allocations after.heap ⟨base, 1⟩ 0 word ∧
        NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) ⟨base, 1⟩ ∧ NativeSetRegistryViewProtected scratch after ⟨base, 1⟩ ∧
        ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ NativeWordBuffersDisjoint (nativeGCAllocationBuffer gcBase 6) ⟨base, 1⟩ := by
  have records := (nativeGCIteratorInitial_prefix initial run).2.1
  have protectedAfter : NativeSetRegistryViewProtected scratch after ⟨base, 1⟩ := by
    intro peer peerTable peerState present
    rw [records] at present
    exact view.protectedView peer peerTable peerState present
  cases run with
  | track acquire context binding track actual =>
    rename_i acquired acquiredHeap gcState currentHead acquireEvents contextEvents trackEvents
    have before := nativeGCIteratorByteAcquireRun_count_cover initial view acquire
    obtain ⟨word, read, iteratorSeparate⟩ := before.2.2
    have contextSame := nativeGCIteratorByteAcquireRun_context_unchanged gcMalloc addresses values object state.metadata.used count type tstate interpGCOffset initial.interpreter initial.head acquire
      initial.interpreterRead initial.generationRead initial.countInterpreterSeparate initial.referenceInterpreterSeparate initial.countGenerationSeparate initial.referenceGenerationSeparate context
    have sameHead := contextSame.2
    subst currentHead
    obtain ⟨gcBase, sameIterator, fresh, allocations⟩ := nativeGCIteratorByteAcquireRun_initialized_fresh gcMalloc addresses values object state.metadata.used count type acquire
    have nodeSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeGCPrefixBuffer_allocation_subview gcBase 6) (nativeWordSubview_refl _)
      (nativeGCIteratorFresh_view registry.allocations gcBase fresh _ view.owned)
    have referenceHeadSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object) (nativeWordSubview_refl _)
      (initial.neighbors object table state initial.present).1.1
    have headNow := nativeGCIteratorByteAcquireRun_initialized_read gcMalloc addresses values object state.metadata.used count type acquire _ 1 initial.last initial.headRead initial.countHeadSeparate referenceHeadSeparate
    have currentLastSeparate : ∀ last, acquired.heap (initial.head + 8) = some last → NativeWordBuffersDisjoint (nativeGCPrefixBuffer last) ⟨base, 1⟩ := by
      intro last found
      have sameLast := Option.some.inj (found.symm.trans headNow.observed)
      subst last
      exact lastSeparate
    have fromObject : iterator - 16 = gcBase := by rw [sameIterator]; exact nativeGCObjectAddress_prefix gcBase
    rw [fromObject] at track
    have frame := nativeGCTrackRun_frame acquired.allocations acquired.heap gcBase initial.head track _ nodeSeparate headSeparate currentLastSeparate
    have wordNow : NativeOwnedWordRead acquired.allocations (nativeAlignedByteWordHeap afterHeap) ⟨base, 1⟩ 0 word :=
      ⟨read.owned, read.inside, (frame base (nativeWordAddress_member _ 0 (by change 0 < 1; decide))).trans read.observed⟩
    have byteValid := nativeOwnedByteRun_valid acquired.allocations actual before.1
    have aligned : base % 8 = 0 := (nativeWordOwns_valid registry.allocations initial.ready.allocations _ view.owned).2.1
    have acquireMatching := (nativeGCIteratorByteAcquireRun_post dummy objectValue scratch hash registry graph initial.ready initial.heap initial.byteValid gcMalloc addresses values initial.protectedCount object table count type state initial.present acquire).2.1
    have oldWord : nativeByteLoadLE acquiredHeap base 8 = some word := by
      rw [← nativeAlignedByteWordHeap_at acquiredHeap base aligned, ← acquireMatching]
      exact read.observed
    have sameWord : nativeAlignedByteWordHeap afterHeap base = nativeAlignedByteWordHeap acquiredHeap base := by
      rw [← acquireMatching]
      exact frame base (nativeWordAddress_member _ 0 (by change 0 < 1; decide))
    have countFrame := nativeAlignedByteWordHeap_subread_frame acquiredHeap afterHeap before.1 byteValid base word addresses.count 4 aligned oldWord sameWord view.lower view.upper
    exact ⟨byteValid, countFrame.trans before.2.1, word, wordNow, iteratorSeparate, protectedAfter, gcBase, sameIterator,
      nativeGCIteratorFresh_view registry.allocations gcBase fresh _ view.owned⟩

end LNF.Reducible
