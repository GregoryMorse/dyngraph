module

public import LNF.Reducible.SourceDfsDeletionOuterRun

public section

/-! Whole finite normal deletion effects join both actual source seed
    families. Supported history still does not claim whole caller exhaustion,
    valid post-update D1/D2 data or physical/interpreter equivalence. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceDeletionCompleteHistory (tree children intervals reverse graph : Nat) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceDeletionCompleteHistory tree children intervals reverse graph state state
  | deletion {before middle after : OwnedHeap} {pred : Nat} {source target : Int}
      (head : SourceDeletionWholeRun tree children intervals reverse graph pred source target before middle)
      (tail : SourceDeletionCompleteHistory tree children intervals reverse graph middle after) :
      SourceDeletionCompleteHistory tree children intervals reverse graph before after
  | supported {before middle after : OwnedHeap}
      (head : SourceDeletionSelectorHistory tree children intervals reverse graph before middle)
      (tail : SourceDeletionCompleteHistory tree children intervals reverse graph middle after) :
      SourceDeletionCompleteHistory tree children intervals reverse graph before after

theorem sourceDeletionCompleteHistory_history {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionCompleteHistory tree children intervals reverse graph before after) :
    SourceMaintainedHistory tree children intervals reverse graph before after := by
  induction run with
  | done => exact .done _
  | deletion head tail ih =>
    have effect := sourceDeletionWhole_effect storage head
    exact sourceMaintainedHistory_trans effect.1 (ih (deletionEffect_storage storage effect))
  | supported head tail ih =>
    have history := sourceDeletionSelectorHistory_history storage head
    exact sourceMaintainedHistory_trans history (ih (sourceMaintainedHistory_projection storage history))

universe u
variable {N : Type u}

theorem sourceInitDeletionCompleteHistory_outerMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {constructed before : OwnedHeap} {constructor : TreeConstructorLayout} {cell : Nat}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label root = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (seed : SourceInitDfsRun constructor cell layout.intervals layout.reverse (taggedNativeGraph heap layout.graph) constructed)
    (history : SourceDeletionCompleteHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (reads : SourceDefaultPayloadReads layout root source target before.heap env tree clock) :
    SourceOuterMemory layout root source target successors before env tree clock :=
  sourceInitMaintainedHistory_outerMemory treeAddress childAddress parentAddress rootLabel nativeReads seed
    (sourceDeletionCompleteHistory_history (sourceInitDfs_maintained nativeReads seed) history) graphReads reads

theorem sourceRebuildDeletionCompleteHistory_outerMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {rebuilt before : OwnedHeap} {constructor : TreeConstructorLayout}
    {sources allsources stack visited : Nat} {order : Option Nat}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label root = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (rebuild : SourceWholeRebuildRun constructor sources layout.graph allsources stack visited layout.intervals layout.reverse order
      (taggedNativeGraph heap layout.graph) rebuilt)
    (history : SourceDeletionCompleteHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph rebuilt before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (reads : SourceDefaultPayloadReads layout root source target before.heap env tree clock) :
    SourceOuterMemory layout root source target successors before env tree clock :=
  sourceRebuildMaintainedHistory_outerMemory treeAddress childAddress parentAddress rootLabel nativeReads rebuild
    (sourceDeletionCompleteHistory_history (sourceWholeRebuild_maintained nativeReads rebuild) history) graphReads reads

end LNF.Reducible.DfsD3
