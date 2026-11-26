module

public import LNF.Reducible.SourceNativeGCByteAcquire
public import LNF.NativeGCTrackContext

public section

/-! Current old context/list words survive actual false-guard acquisition.
Full count-byte and set-reference footprints supply ordinary initial ranges;
fresh GC geometry derives separation from new header/iterator stores. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

theorem nativeGCIteratorByteAcquireRun_initialized_owned_frame (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (object used count type : Nat)
    {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {iterator : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorByteAcquireRun malloc addresses values object used count type registry heap (.fieldsInitialized iterator) after afterHeap events)
    (view : NativeWordBuffer) (owned : NativeWordOwns registry.allocations view)
    (countSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨view.base, 8 * view.words⟩)
    (referenceSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) view) :
    NativeWordOwns after.allocations view ∧ ∀ address, NativeWordMember view address → after.heap address = registry.heap address := by
  cases run with
  | initialized prologue body actual =>
    have before := nativeGCIteratorBytePrologueRun_owned_frame malloc addresses values prologue view owned countSeparate
    obtain ⟨gcBase, sameIterator, fresh, allocations⟩ := nativeGCIteratorBytePrologueRun_fresh_allocation malloc addresses values prologue
    have separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) view := by
      rw [sameIterator]
      exact nativeWordSubview_disjoint _ _ _ _ (nativeGCIterator_allocation_subview gcBase) (nativeWordSubview_refl view)
        (nativeGCIteratorFresh_view registry.allocations gcBase fresh view owned)
    exact ⟨before.1, fun address member =>
      (nativeSetIteratorOwnedAcquireRun_frame _ _ iterator object used count type body view separate referenceSeparate address member).trans (before.2 address member)⟩

theorem nativeGCIteratorByteAcquireRun_initialized_fresh (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (object used count type : Nat)
    {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {iterator : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorByteAcquireRun malloc addresses values object used count type registry heap (.fieldsInitialized iterator) after afterHeap events) :
    ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ NativeGCIteratorFresh registry.allocations gcBase ∧
      after.allocations = nativeGCAllocationBuffer gcBase 6 :: registry.allocations := by
  cases run with
  | initialized prologue body actual =>
    obtain ⟨gcBase, sameIterator, fresh, allocations⟩ := nativeGCIteratorBytePrologueRun_fresh_allocation malloc addresses values prologue
    exact ⟨gcBase, sameIterator, fresh, allocations⟩

theorem nativeGCIteratorByteAcquireRun_initialized_read (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (object used count type : Nat)
    {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {iterator : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorByteAcquireRun malloc addresses values object used count type registry heap (.fieldsInitialized iterator) after afterHeap events)
    (view : NativeWordBuffer) (index value : Nat) (read : NativeOwnedWordRead registry.allocations registry.heap view index value)
    (countSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨view.base, 8 * view.words⟩)
    (referenceSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) view) :
    NativeOwnedWordRead after.allocations after.heap view index value := by
  have retained := nativeGCIteratorByteAcquireRun_initialized_owned_frame malloc addresses values object used count type run view read.owned countSeparate referenceSeparate
  exact ⟨retained.1, read.inside, (retained.2 _ (nativeWordAddress_member view index read.inside)).trans read.observed⟩

theorem nativeGCIteratorByteAcquireRun_context_unchanged (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (object used count type tstate interpGCOffset interpreter head : Nat)
    {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {iterator : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorByteAcquireRun malloc addresses values object used count type registry heap (.fieldsInitialized iterator) after afterHeap events)
    (interpreterRead : NativeOwnedWordRead registry.allocations registry.heap (nativeThreadInterpreterBuffer tstate) 0 interpreter)
    (generationRead : NativeOwnedWordRead registry.allocations registry.heap (nativeGCGeneration0PointerBuffer (interpreter + interpGCOffset)) 0 head)
    (countInterpreterSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨tstate + 16, 8⟩)
    (referenceInterpreterSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) (nativeThreadInterpreterBuffer tstate))
    (countGenerationSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨interpreter + interpGCOffset + 96, 8⟩)
    (referenceGenerationSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) (nativeGCGeneration0PointerBuffer (interpreter + interpGCOffset)))
    {gcState actualHead : Nat} {contextEvents : List NativeOwnedMemoryEvent}
    (context : NativeGCTrackContextRun after.allocations after.heap tstate interpGCOffset gcState actualHead contextEvents) :
    gcState = interpreter + interpGCOffset ∧ actualHead = head := by
  have interpreterNow := nativeGCIteratorByteAcquireRun_initialized_read malloc addresses values object used count type run _ 0 interpreter interpreterRead countInterpreterSeparate referenceInterpreterSeparate
  have generationNow := nativeGCIteratorByteAcquireRun_initialized_read malloc addresses values object used count type run _ 0 head generationRead countGenerationSeparate referenceGenerationSeparate
  cases context with
  | resolve currentInterpreter actualHead currentRead currentHeadRead =>
    have sameInterpreter := Option.some.inj (currentRead.observed.symm.trans interpreterNow.observed)
    subst currentInterpreter
    exact ⟨rfl, Option.some.inj (currentHeadRead.observed.symm.trans generationNow.observed)⟩

end LNF.Reducible
