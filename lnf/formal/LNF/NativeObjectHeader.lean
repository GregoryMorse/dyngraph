module

public import LNF.NativeReferenceCount

public section

/-! Conditional ordinary eight-byte non-debug/non-trace/non-tracemalloc
PyObject/type prefix. Static type init stores
ob_type, reads tp_flags, excludes HEAPTYPE, then stores birth count one.
Zero DECREF loads the actual type/destructor before callback handoff; callback,
GC, tracing/debug accounting and allocator implementation are separate. -/

set_option autoImplicit false
namespace LNF

@[expose] def nativeObjectHeaderBuffer (object : Nat) : NativeWordBuffer := ⟨object, 2⟩

@[expose] def nativeTypePrefixBuffer (type : Nat) : NativeWordBuffer := ⟨type, 22⟩

@[expose] def NativeObjectHeaderWords (heap : NativeWordHeap) (object count type : Nat) : Prop :=
  heap object = some count ∧ heap (object + 8) = some type

@[expose] def nativeObjectHeaderInit (heap : NativeWordHeap) (object type : Nat) : NativeWordHeap :=
  nativeWordStore (nativeWordStore heap (object + 8) type) object 1

inductive NativeObjectHeaderInitRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object type : Nat) :
    NativeWordHeap → List NativeOwnedMemoryEvent → Prop where
  | staticType (flags : Nat) : NativeWordOwns allocations (nativeObjectHeaderBuffer object) → type < 2 ^ 64 →
      NativeOwnedWordRead allocations (nativeWordStore heap (object + 8) type) (nativeTypePrefixBuffer type) 21 flags →
      flags &&& (2 ^ 9) = 0 →
      NativeObjectHeaderInitRun allocations heap object type (nativeObjectHeaderInit heap object type)
        [.write (.store (nativeObjectHeaderBuffer object) 1 type), .read (nativeTypePrefixBuffer type) 21 flags,
          .write (.store (nativeObjectHeaderBuffer object) 0 1)]

theorem nativeObjectHeaderInitRun_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object type flags : Nat)
    (owned : NativeWordOwns allocations (nativeObjectHeaderBuffer object)) (bounded : type < 2 ^ 64)
    (typeOwned : NativeWordOwns allocations (nativeTypePrefixBuffer type)) (observed : heap (type + 168) = some flags)
    (staticType : flags &&& (2 ^ 9) = 0) (separate : NativeWordBuffersDisjoint (nativeObjectHeaderBuffer object) (nativeTypePrefixBuffer type)) :
    NativeObjectHeaderInitRun allocations heap object type (nativeObjectHeaderInit heap object type)
      [.write (.store (nativeObjectHeaderBuffer object) 1 type), .read (nativeTypePrefixBuffer type) 21 flags,
        .write (.store (nativeObjectHeaderBuffer object) 0 1)] := by
  exact .staticType flags owned bounded ⟨typeOwned, by change 21 < 22; decide,
    (nativeWordStore_frame heap _ _ separate 1 (by change 1 < 2; decide) type _
      (nativeWordAddress_member _ 21 (by change 21 < 22; decide))).trans observed⟩ staticType

theorem nativeObjectHeaderInitRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object type : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeObjectHeaderInitRun allocations heap object type after events) :
    NativeOwnedMemoryRun allocations events heap after := by
  cases run with
  | staticType flags owned bounded read staticType =>
    exact .next (.write (.store heap _ 1 type owned (by change 1 < 2; decide))) (.next (.read read)
      (.next (.write (.store _ _ 0 1 owned (by change 0 < 2; decide))) (.done _)))

theorem nativeObjectHeaderInitRun_result (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object type : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeObjectHeaderInitRun allocations heap object type after events) :
    NativeObjectHeaderWords after object 1 type ∧ events.length = 3 := by
  cases run with
  | staticType flags owned bounded read staticType =>
    refine ⟨?_, rfl⟩
    simp [NativeObjectHeaderWords, nativeObjectHeaderInit, nativeWordStore, Nat.mod_eq_of_lt bounded]

theorem nativeObjectHeaderInitRun_frame (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object type : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeObjectHeaderInitRun allocations heap object type after events)
    (kept : NativeWordBuffer) (separate : NativeWordBuffersDisjoint (nativeObjectHeaderBuffer object) kept)
    (address : Nat) (member : NativeWordMember kept address) : after address = heap address := by
  cases run
  exact (nativeWordStore_frame _ _ kept separate 0 (by change 0 < 2; decide) 1 address member).trans
    (nativeWordStore_frame heap _ kept separate 1 (by change 1 < 2; decide) type address member)

theorem nativeObjectHeaderWords_store_client (heap : NativeWordHeap) (object count type address value : Nat)
    (words : NativeObjectHeaderWords heap object count type) (afterHeader : object + 16 ≤ address) :
    NativeObjectHeaderWords (nativeWordStore heap address value) object count type :=
  ⟨(nativeWordStore_other heap address object value (by omega)).trans words.1,
    (nativeWordStore_other heap address (object + 8) value (by omega)).trans words.2⟩

inductive NativeObjectDeallocatorLoadRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object : Nat) :
    Nat → Nat → List NativeOwnedMemoryEvent → Prop where
  | load (type destructor : Nat) : NativeOwnedWordRead allocations heap (nativeObjectHeaderBuffer object) 1 type →
      NativeOwnedWordRead allocations heap (nativeTypePrefixBuffer type) 6 destructor →
      NativeObjectDeallocatorLoadRun allocations heap object type destructor
        [.read (nativeObjectHeaderBuffer object) 1 type, .read (nativeTypePrefixBuffer type) 6 destructor]

theorem nativeObjectDeallocatorLoadRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object type destructor : Nat)
    {events : List NativeOwnedMemoryEvent} (run : NativeObjectDeallocatorLoadRun allocations heap object type destructor events) :
    NativeOwnedMemoryRun allocations events heap heap ∧ events.length = 2 := by
  cases run with
  | load typeRead destructorRead => exact ⟨.next (.read typeRead) (.next (.read destructorRead) (.done _)), rfl⟩

inductive NativeReferenceDeallocatorHandoffRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object type destructor : Nat) :
    NativeWordHeap → List NativeOwnedMemoryEvent → Prop where
  | handoff {after : NativeWordHeap} {referenceEvents loadEvents : List NativeOwnedMemoryEvent} :
      NativeReferenceCountRun allocations heap object false 1 after true referenceEvents →
      NativeObjectDeallocatorLoadRun allocations after object type destructor loadEvents →
      NativeReferenceDeallocatorHandoffRun allocations heap object type destructor after (referenceEvents ++ loadEvents)

theorem nativeReferenceDeallocatorHandoffRun_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object type destructor : Nat)
    (owned : NativeWordOwns allocations (nativeObjectHeaderBuffer object)) (words : NativeObjectHeaderWords heap object 1 type)
    (typeOwned : NativeWordOwns allocations (nativeTypePrefixBuffer type)) (destructorWord : heap (type + 48) = some destructor)
    (separate : NativeWordBuffersDisjoint (nativeObjectHeaderBuffer object) (nativeTypePrefixBuffer type)) :
    ∃ after events, NativeReferenceDeallocatorHandoffRun allocations heap object type destructor after events := by
  have referenceSubview : NativeWordSubview (nativeReferenceCountBuffer object) (nativeObjectHeaderBuffer object) := ⟨0, rfl, by change 0 + 1 ≤ 2; decide⟩
  have reference := nativeReferenceCountRun_exists allocations heap object 1 (nativeWordOwns_subview allocations _ _ owned referenceSubview)
    words.1 (by decide) (by decide) false (by intro impossible; cases impossible)
  have typeRead : NativeOwnedWordRead allocations (nativeWordStore heap object 0) (nativeObjectHeaderBuffer object) 1 type :=
    ⟨owned, by change 1 < 2; decide, (nativeWordStore_other heap object (object + 8) 0 (by omega)).trans words.2⟩
  have destructorRead : NativeOwnedWordRead allocations (nativeWordStore heap object 0) (nativeTypePrefixBuffer type) 6 destructor :=
    ⟨typeOwned, by change 6 < 22; decide,
      (nativeWordStore_frame heap _ _ separate 0 (by change 0 < 2; decide) 0 _
        (nativeWordAddress_member _ 6 (by change 6 < 22; decide))).trans destructorWord⟩
  exact ⟨_, _, .handoff (by simpa [nativeReferenceCountResult] using reference) (.load type destructor typeRead destructorRead)⟩

theorem nativeReferenceDeallocatorHandoffRun_result (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object type destructor : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeReferenceDeallocatorHandoffRun allocations heap object type destructor after events) :
    after object = some 0 ∧ NativeOwnedMemoryRun allocations events heap after ∧ events.length = 4 := by
  cases run with
  | handoff reference loads =>
    have first := nativeReferenceCountRun_result allocations heap object reference
    have last := nativeObjectDeallocatorLoadRun_memory allocations _ object type destructor loads
    exact ⟨(nativeReferenceCountRun_zero_handoff allocations heap object reference).mpr rfl,
      nativeOwnedMemoryRun_append allocations (nativeReferenceCountRun_memory allocations heap object reference) last.1,
      by simp only [List.length_append]; omega⟩

end LNF
