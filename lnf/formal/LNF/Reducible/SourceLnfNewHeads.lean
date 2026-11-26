module

public import LNF.Reducible.SourceLnfRootPhase

public section

/-! Actual committed tuple unpack and head-is-not-None comprehension.
    Reads inspect the current referenced two-slot records, not an abstract
    precomputed accepted-head set. The native target is freshly allocated. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceLnfArrayValues (heap : Heap) (address : Nat) : Option (List Value) :=
  match heap address with | some (.array values) => some values | _ => none

inductive SourceLnfCommittedUnpackRun (heap : Heap) : Value → Value → Value → Prop where
  | pair {address : Nat} {head body : Value} (typed : heap address = some (.array [head, body])) :
      SourceLnfCommittedUnpackRun heap (.reference address) head body

inductive SourceLnfNewHeadsCollectRun (target : Nat) : List Value → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfNewHeadsCollectRun target [] state state
  | skip {record body : Value} {rest : List Value} {before after : OwnedHeap}
      (unpack : SourceLnfCommittedUnpackRun before.heap record .none body)
      (tail : SourceLnfNewHeadsCollectRun target rest before after) : SourceLnfNewHeadsCollectRun target (record :: rest) before after
  | add {record body : Value} {head : Int} {rest : List Value} {before after : OwnedHeap} {added : Heap}
      (unpack : SourceLnfCommittedUnpackRun before.heap record (.integer head) body)
      (add : SourceNativeGraphSetRun .add before.heap (.reference target) head added)
      (tail : SourceLnfNewHeadsCollectRun target rest ⟨added, before.owners⟩ after) : SourceLnfNewHeadsCollectRun target (record :: rest) before after

theorem sourceLnfNewHeadsCollectRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {target : Nat} {records : List Value}
    (memory : SourceLnfOverlayMemory origin before layout) (fresh : origin target = none)
    (oldFrame : ExistingObjectFrame origin before.heap) (run : SourceLnfNewHeadsCollectRun target records before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  induction run with
  | done => exact ⟨oldFrame, memory⟩
  | skip unpack tail ih => exact ih memory oldFrame
  | add unpack add tail ih =>
    exact ih (sourceLnfOverlayMemory_nativeSet memory add) (sourceLnfFreshSet_oldFrame fresh oldFrame add)

inductive SourceLnfNewHeadsRun (layout : SourceLnfOverlayLayout) (before : OwnedHeap) : Nat → OwnedHeap → Prop where
  | collect {records : List Value} {target : Nat} {started after : OwnedHeap}
      (read : sourceLnfArrayValues before.heap layout.committed = some records)
      (allocate : allocateOwned before target (.privateStorage 68) (.set []) = some started)
      (loop : SourceLnfNewHeadsCollectRun target records started after) : SourceLnfNewHeadsRun layout before target after

theorem sourceLnfNewHeadsRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {target : Nat}
    (memory : SourceLnfOverlayMemory origin before layout) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfNewHeadsRun layout before target after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  cases run with
  | collect read allocate loop =>
    exact sourceLnfNewHeadsCollectRun_protect (sourceLnfOverlayMemory_allocate memory allocate)
      (sourceAllocation_originalFresh oldFrame allocate) (existingObjects_trans oldFrame (allocateOwned_existingObjects allocate)) loop

end LNF.Reducible.DfsD3
