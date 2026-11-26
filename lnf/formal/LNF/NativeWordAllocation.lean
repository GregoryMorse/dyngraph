module

public import LNF.NativeWordLifetime

public section

/-! Primitive fresh client-block allocation. New words are logically
uninitialized until the source writes/clears them, not physically zeroed.
Ordinary valid/fresh return-range provenance derives old client frames,
new ownership and lifetime validity. Malloc implementation/metadata and
actual byte/compiler/refcount/GC effects are separate obligations. -/

set_option autoImplicit false
namespace LNF

@[expose] def nativeWordAllocateHeap (heap : NativeWordHeap) (fresh : NativeWordBuffer) : NativeWordHeap :=
  fun address => if NativeWordMember fresh address then none else heap address

theorem nativeWordAllocateHeap_frame (heap : NativeWordHeap) (fresh kept : NativeWordBuffer)
    (separate : NativeWordBuffersDisjoint fresh kept) (address : Nat) (member : NativeWordMember kept address) :
    nativeWordAllocateHeap heap fresh address = heap address :=
  nativeWordRetireHeap_frame heap fresh kept separate address member

theorem nativeWordAllocateHeap_valid (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (fresh : NativeWordBuffer) :
    NativeWordHeapValid (nativeWordAllocateHeap heap fresh) := nativeWordRetireHeap_valid heap heapValid fresh

theorem nativeWordAllocateHeap_owned_frame (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (fresh view : NativeWordBuffer)
    (separate : ∀ owner, owner ∈ allocations → NativeWordBuffersDisjoint fresh owner)
    (owned : NativeWordOwns allocations view) (address : Nat) (member : NativeWordMember view address) :
    nativeWordAllocateHeap heap fresh address = heap address := by
  obtain ⟨owner, live, subview⟩ := owned
  exact nativeWordAllocateHeap_frame heap fresh owner (separate owner live) address (nativeWordSubview_member view owner subview address member)

inductive NativeWordAllocateStep : List NativeWordBuffer → NativeWordHeap → NativeWordBuffer → List NativeWordBuffer → NativeWordHeap → Prop where
  | allocate (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (fresh : NativeWordBuffer) : NativeWordBufferValid fresh →
      (∀ owner, owner ∈ allocations → NativeWordBuffersDisjoint fresh owner) →
      NativeWordAllocateStep allocations heap fresh (fresh :: allocations) (nativeWordAllocateHeap heap fresh)

theorem nativeWordAllocateStep_valid {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap} {fresh : NativeWordBuffer}
    (step : NativeWordAllocateStep allocations heap fresh resultAllocations resultHeap) (valid : NativeWordAllocationsValid allocations)
    (heapValid : NativeWordHeapValid heap) : NativeWordAllocationsValid resultAllocations ∧ NativeWordHeapValid resultHeap := by
  cases step with
  | allocate freshValid separate =>
    exact ⟨nativeWordAllocationsValid_cons _ valid _ freshValid separate, nativeWordAllocateHeap_valid _ heapValid _⟩

end LNF
