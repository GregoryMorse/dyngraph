module

public import LNF.NativeWordAllocation
import LNF.NativeObjectHeader

public section

/-! Two-word GC prefix precedes the returned object. Allocation/free use the
WHOLE prefix+payload owner; object/iterator/header views borrow from it. Literal
zero prefix stores are BEFORE generation count update/possible collection.
Allocator, int-field bytes, collection/callback and installed ABI stay open. -/

set_option autoImplicit false
namespace LNF

@[expose] def nativeGCPrefixBuffer (gcBase : Nat) : NativeWordBuffer := ⟨gcBase, 2⟩

@[expose] def nativeGCAllocationBuffer (gcBase payloadWords : Nat) : NativeWordBuffer := ⟨gcBase, 2 + payloadWords⟩

@[expose] def nativeGCObjectAddress (gcBase : Nat) : Nat := gcBase + 16

@[expose] def NativeGCWords (heap : NativeWordHeap) (gcBase next previous : Nat) : Prop :=
  heap gcBase = some next ∧ heap (gcBase + 8) = some previous

@[expose] def nativeGCPrefixInit (heap : NativeWordHeap) (gcBase : Nat) : NativeWordHeap :=
  nativeWordStore (nativeWordStore heap gcBase 0) (gcBase + 8) 0

theorem nativeGCPrefixBuffer_allocation_subview (gcBase payloadWords : Nat) :
    NativeWordSubview (nativeGCPrefixBuffer gcBase) (nativeGCAllocationBuffer gcBase payloadWords) :=
  ⟨0, rfl, by change 0 + 2 ≤ 2 + payloadWords; omega⟩

theorem nativeGCObject_allocation_subview (gcBase payloadWords : Nat) :
    NativeWordSubview ⟨nativeGCObjectAddress gcBase, payloadWords⟩ (nativeGCAllocationBuffer gcBase payloadWords) :=
  ⟨2, rfl, Nat.le_refl _⟩

theorem nativeGCObjectAddress_prefix (gcBase : Nat) : nativeGCObjectAddress gcBase - 16 = gcBase := by
  simp [nativeGCObjectAddress]

theorem nativeGCPrefix_object_disjoint (gcBase payloadWords : Nat) :
    NativeWordBuffersDisjoint (nativeGCPrefixBuffer gcBase) ⟨nativeGCObjectAddress gcBase, payloadWords⟩ :=
  Or.inl (Nat.le_refl _)

theorem nativeGCPrefixInit_words (heap : NativeWordHeap) (gcBase : Nat) : NativeGCWords (nativeGCPrefixInit heap gcBase) gcBase 0 0 := by
  simp [NativeGCWords, nativeGCPrefixInit, nativeWordStore]

theorem nativeGCPrefixInit_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase : Nat)
    (owned : NativeWordOwns allocations (nativeGCPrefixBuffer gcBase)) :
    NativeOwnedMemoryRun allocations [.write (.store (nativeGCPrefixBuffer gcBase) 0 0), .write (.store (nativeGCPrefixBuffer gcBase) 1 0)]
      heap (nativeGCPrefixInit heap gcBase) :=
  .next (.write (.store heap _ 0 0 owned (by change 0 < 2; decide)))
    (.next (.write (.store _ _ 1 0 owned (by change 1 < 2; decide))) (.done _))

theorem nativeGCPrefixInit_frame (heap : NativeWordHeap) (gcBase : Nat) (kept : NativeWordBuffer)
    (separate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer gcBase) kept) (address : Nat) (member : NativeWordMember kept address) :
    nativeGCPrefixInit heap gcBase address = heap address :=
  (nativeWordStore_frame _ _ kept separate 1 (by change 1 < 2; decide) 0 address member).trans
    (nativeWordStore_frame heap _ kept separate 0 (by change 0 < 2; decide) 0 address member)

theorem nativeGCAllocation_release (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase payloadWords : Nat)
    (live : nativeGCAllocationBuffer gcBase payloadWords ∈ allocations) :
    NativeWordReleaseStep allocations heap (nativeGCAllocationBuffer gcBase payloadWords)
      (nativeWordRetireAllocations allocations (nativeGCAllocationBuffer gcBase payloadWords))
      (nativeWordRetireHeap heap (nativeGCAllocationBuffer gcBase payloadWords)) := .release allocations heap _ live

theorem nativeGCAllocation_release_invalid (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (gcBase payloadWords : Nat) (live : nativeGCAllocationBuffer gcBase payloadWords ∈ allocations) (positive : 0 < payloadWords) :
    ¬ NativeWordOwns (nativeWordRetireAllocations allocations (nativeGCAllocationBuffer gcBase payloadWords))
      ⟨nativeGCObjectAddress gcBase, payloadWords⟩ :=
  nativeWordRetireAllocations_not_owns allocations valid _ _ live (nativeGCObject_allocation_subview gcBase payloadWords) positive

end LNF
