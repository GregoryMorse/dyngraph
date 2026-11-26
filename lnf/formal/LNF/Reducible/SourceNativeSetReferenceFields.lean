module

public import LNF.NativeReferenceCount
public import LNF.Reducible.SourceNativeSetIteratorFields

public section

/-! Reference-counter word views are derived from actual owned set/iterator
payloads. The SAME counter primitive preserves iterator client fields and set
metadata/table words BEFORE a possible type-deallocator handoff. Header count
changes are explicit; whole-object word frames are not claimed. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

theorem nativeReferenceCountBuffer_set_subview (object : Nat) : NativeWordSubview (nativeReferenceCountBuffer object) (nativeSetObjectBuffer object) :=
  ⟨0, rfl, by change 0 + 1 ≤ 25; decide⟩

theorem nativeReferenceCountBuffer_iterator_subview (iterator : Nat) : NativeWordSubview (nativeReferenceCountBuffer iterator) (nativeSetIteratorBuffer iterator) :=
  ⟨0, rfl, by change 0 + 1 ≤ 6; decide⟩

theorem nativeReferenceCountRun_iterator_fields (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    {adding : Bool} {count : Nat} {after : NativeWordHeap} {deallocate : Bool} {events : List NativeOwnedMemoryEvent}
    (run : NativeReferenceCountRun allocations heap iterator adding count after deallocate events) (fields : NativeSetIteratorFields)
    (represented : NativeSetIteratorWords heap iterator fields) : NativeSetIteratorWords after iterator fields :=
  ⟨(nativeReferenceCountRun_outside allocations heap iterator run (iterator + 16) (by omega)).trans represented.1,
    (nativeReferenceCountRun_outside allocations heap iterator run (iterator + 24) (by omega)).trans represented.2.1,
    (nativeReferenceCountRun_outside allocations heap iterator run (iterator + 32) (by omega)).trans represented.2.2.1,
    (nativeReferenceCountRun_outside allocations heap iterator run (iterator + 40) (by omega)).trans represented.2.2.2⟩

theorem nativeReferenceCountRun_set_fields (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object : Nat)
    {adding : Bool} {count : Nat} {after : NativeWordHeap} {deallocate : Bool} {events : List NativeOwnedMemoryEvent}
    (run : NativeReferenceCountRun allocations heap object adding count after deallocate events)
    (dummy : Nat) (objectValue : Nat → V) (table : Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) :
    NativeSetStoredWords after dummy objectValue object table state := by
  have referenceSubview : NativeWordSubview (nativeReferenceCountBuffer object) (nativeSetHeaderBuffer object) := ⟨0, rfl, by change 0 + 1 ≤ 8; decide⟩
  have separate := nativeWordSubview_disjoint _ _ _ _ referenceSubview (nativeWordSubview_refl _) storage.2.2.symm
  exact ⟨(nativeReferenceCountRun_outside allocations heap object run (object + 16) (by omega)).trans represented.1,
    (nativeReferenceCountRun_outside allocations heap object run (object + 24) (by omega)).trans represented.2.1,
    (nativeReferenceCountRun_outside allocations heap object run (object + 32) (by omega)).trans represented.2.2.1,
    (nativeReferenceCountRun_outside allocations heap object run (object + 40) (by omega)).trans represented.2.2.2.1,
    nativeSetTableWords_frame heap after dummy objectValue table state.array.entries represented.2.2.2.2.1
      (nativeReferenceCountRun_frame allocations heap object run _ separate), represented.2.2.2.2.2⟩

end LNF.Reducible
