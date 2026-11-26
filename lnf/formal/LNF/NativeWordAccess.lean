module

public import LNF.NativeWordOwnership

public section

/-! Owned observed word reads interleaved with the existing primitive writes.
Reads require an initialized live word, preserve the heap, and never use a
default value as evidence. This is the ordinary memory-effect boundary;
compiler/byte/allocator/refcount/GC and machine costs remain separate. -/

set_option autoImplicit false
namespace LNF

structure NativeOwnedWordRead (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (buffer : NativeWordBuffer) (index value : Nat) : Prop where
  owned : NativeWordOwns allocations buffer
  inside : index < buffer.words
  observed : heap (nativeWordAddress buffer index) = some value

theorem nativeOwnedWordRead_range (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (buffer : NativeWordBuffer) (index value : Nat)
    (read : NativeOwnedWordRead allocations heap buffer index value) :
    0 < nativeWordAddress buffer index ∧ nativeWordAddress buffer index + 8 < 2 ^ 64 := by
  have bounds := nativeWordAddress_range buffer (nativeWordOwns_valid allocations valid buffer read.owned) index read.inside
  exact ⟨bounds.1, bounds.2.2⟩

theorem nativeOwnedWordRead_value (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (heapValid : NativeWordHeapValid heap) (buffer : NativeWordBuffer) (index value : Nat)
    (read : NativeOwnedWordRead allocations heap buffer index value) : value < 2 ^ 64 :=
  heapValid _ value read.observed

inductive NativeOwnedMemoryEvent where
  | read (buffer : NativeWordBuffer) (index value : Nat)
  | write (event : NativeWordPrimitiveEvent)

inductive NativeOwnedMemoryStep (allocations : List NativeWordBuffer) : NativeOwnedMemoryEvent → NativeWordHeap → NativeWordHeap → Prop where
  | read {heap : NativeWordHeap} {buffer : NativeWordBuffer} {index value : Nat} :
      NativeOwnedWordRead allocations heap buffer index value → NativeOwnedMemoryStep allocations (.read buffer index value) heap heap
  | write {event : NativeWordPrimitiveEvent} {heap result : NativeWordHeap} :
      NativeOwnedWordStep allocations event heap result → NativeOwnedMemoryStep allocations (.write event) heap result

theorem nativeOwnedMemoryStep_heap_valid (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    {event : NativeOwnedMemoryEvent} {heap result : NativeWordHeap} (step : NativeOwnedMemoryStep allocations event heap result)
    (heapValid : NativeWordHeapValid heap) : NativeWordHeapValid result := by
  cases step with
  | read => exact heapValid
  | write step => exact nativeOwnedWordStep_heap_valid allocations valid step heapValid

inductive NativeOwnedMemoryRun (allocations : List NativeWordBuffer) : List NativeOwnedMemoryEvent → NativeWordHeap → NativeWordHeap → Prop where
  | done (heap : NativeWordHeap) : NativeOwnedMemoryRun allocations [] heap heap
  | next {event : NativeOwnedMemoryEvent} {events : List NativeOwnedMemoryEvent} {heap middle result : NativeWordHeap} :
      NativeOwnedMemoryStep allocations event heap middle → NativeOwnedMemoryRun allocations events middle result →
      NativeOwnedMemoryRun allocations (event :: events) heap result

theorem nativeOwnedMemoryRun_heap_valid (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    {events : List NativeOwnedMemoryEvent} {heap result : NativeWordHeap} (run : NativeOwnedMemoryRun allocations events heap result)
    (heapValid : NativeWordHeapValid heap) : NativeWordHeapValid result := by
  induction run with
  | done => exact heapValid
  | next step rest ih => exact ih (nativeOwnedMemoryStep_heap_valid allocations valid step heapValid)

theorem nativeOwnedMemoryRun_append (allocations : List NativeWordBuffer)
    {first second : List NativeOwnedMemoryEvent} {heap middle result : NativeWordHeap}
    (left : NativeOwnedMemoryRun allocations first heap middle) (right : NativeOwnedMemoryRun allocations second middle result) :
    NativeOwnedMemoryRun allocations (first ++ second) heap result := by
  induction left with
  | done => exact right
  | next step rest ih => exact .next step (ih right)

end LNF
