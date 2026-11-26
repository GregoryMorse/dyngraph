module

public import LNF.Reducible.SourceLnfCollapseLoop

public section

/-! Actual body enumeration/header overlay writes, (head, loopBody) record
    allocation and committed append. Live payload references are returned;
    no mathematical body correctness or immutable body copy is asserted. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfPublishListRun (layout : SourceLnfOverlayLayout) (head : Int) :
    List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfPublishListRun layout head [] state state
  | step {node : Int} {rest : List Int} {before after : OwnedHeap} {written : Heap}
      (write : dictionaryWrite before.heap (.reference layout.heads) node (.integer head) = some written)
      (tail : SourceLnfPublishListRun layout head rest ⟨written, before.owners⟩ after) :
      SourceLnfPublishListRun layout head (node :: rest) before after

theorem sourceLnfPublishListRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {head : Int} {nodes : List Int}
    (memory : SourceLnfOverlayMemory origin before layout) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfPublishListRun layout head nodes before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  induction run with
  | done => exact ⟨oldFrame, memory⟩
  | step write tail ih =>
    exact ih (sourceLnfOverlayMemory_write memory write) (sourceLnfFreshDictionary_oldFrame memory.headsFresh oldFrame write)

inductive SourceLnfCollapsePublishRun (layout : SourceLnfOverlayLayout) (head : Int) (body : Nat)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | publish {nodes : List Int} {written paired : OwnedHeap} {record : Nat} {after : Heap}
      (enumerate : deletionSetInts before.heap (.reference body) = some nodes)
      (writes : SourceLnfPublishListRun layout head nodes before written)
      (tuple : allocateOwned written record (.privateStorage 58) (.array [.integer head, .reference body]) = some paired)
      (append : arrayAppend paired.heap (.reference layout.committed) (.reference record) = some after) :
      SourceLnfCollapsePublishRun layout head body before ⟨after, paired.owners⟩

theorem sourceLnfCollapsePublishRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {head : Int} {body : Nat}
    (memory : SourceLnfOverlayMemory origin before layout) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfCollapsePublishRun layout head body before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  cases run with
  | publish enumerate writes tuple append =>
    have first := sourceLnfPublishListRun_protect memory oldFrame writes
    have second := existingObjects_trans first.1 (allocateOwned_existingObjects tuple)
    have pairedMemory := sourceLnfOverlayMemory_allocate first.2 tuple
    exact ⟨sourceLnfFreshArrayAppend_oldFrame pairedMemory.committedFresh second append,
      sourceLnfOverlayMemory_append pairedMemory append⟩

end LNF.Reducible.DfsD3
