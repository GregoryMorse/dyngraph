module

public import LNF.Reducible.SourceLnfClearHeap

public section

/-! Actual native additions to a fresh affected set. Original freshness is
    derived from allocation, independently of repeated private role labels.
    Set operations transport the produced overlay metadata by object type. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceLnfNativeSet_storageLive {before : OwnedHeap} {after : Heap}
    {method : NativeGraphSetMethod} {receiver : Value} {value : Int}
    (live : StorageLive before)
    (run : SourceNativeGraphSetRun method before.heap receiver value after) :
    StorageLive ⟨after, before.owners⟩ := by
  rcases sourceNativeGraphSetRun_primitive run with same | mutation
  · rw [same]; exact live
  · cases mutation with
    | change typed => exact replaceObject_storageLive _ _ live

theorem sourceLnfOverlayMemory_nativeSet {origin : Heap} {before : OwnedHeap} {after : Heap}
    {layout : SourceLnfOverlayLayout} {method : NativeGraphSetMethod} {receiver : Value} {value : Int}
    (memory : SourceLnfOverlayMemory origin before layout)
    (run : SourceNativeGraphSetRun method before.heap receiver value after) :
    SourceLnfOverlayMemory origin ⟨after, before.owners⟩ layout := by
  have frame := sourceNativeGraphSetRun_nonSetFrame run
  obtain ⟨entries, order, heads⟩ := memory.headsTyped
  obtain ⟨values, committed⟩ := memory.committedTyped
  exact ⟨sourceLnfNativeSet_storageLive memory.live run,
    memory.headsFresh, memory.committedFresh, memory.tupleFresh,
    memory.headsOwned, memory.committedOwned, memory.tupleOwned,
    ⟨entries, order, (frame _ _ heads trivial).trans heads⟩,
    ⟨values, (frame _ _ committed trivial).trans committed⟩,
    (frame _ _ memory.tupleTyped trivial).trans memory.tupleTyped⟩

theorem sourceLnfFreshSet_oldFrame {origin : Heap} {before : OwnedHeap} {after : Heap}
    {address : Nat} {method : NativeGraphSetMethod} {value : Int}
    (fresh : origin address = none) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceNativeGraphSetRun method before.heap (.reference address) value after) :
    ExistingObjectFrame origin after := by
  intro location object typed
  have different : location ≠ address := by intro same; rw [same, fresh] at typed; cases typed
  exact (sourceNativeGraphSetRun_addressFrame different run).trans (oldFrame _ _ typed)

inductive SourceLnfAffectedMaybeAdd (affected : Nat) (header : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | zero (guard : header = 0) : SourceLnfAffectedMaybeAdd affected header before before
  | add {after : Heap} (guard : header ≠ 0)
      (call : SourceNativeGraphSetRun .add before.heap (.reference affected) header after) :
      SourceLnfAffectedMaybeAdd affected header before ⟨after, before.owners⟩

theorem sourceLnfAffectedMaybeAdd_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {affected : Nat} {header : Int}
    (memory : SourceLnfOverlayMemory origin before layout) (fresh : origin affected = none)
    (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfAffectedMaybeAdd affected header before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  cases run with
  | zero => exact ⟨oldFrame, memory⟩
  | add guard call => exact ⟨sourceLnfFreshSet_oldFrame fresh oldFrame call, sourceLnfOverlayMemory_nativeSet memory call⟩

end LNF.Reducible.DfsD3
