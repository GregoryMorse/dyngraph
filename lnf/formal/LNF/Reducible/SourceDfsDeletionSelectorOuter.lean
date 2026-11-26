module

public import LNF.Reducible.SourceDfsDeletionSelectorStorage

public section

/-! Exact selector/ordered-method traces interleave with already supported
    source methods/private writes/restores. Whole hybrid deletion/caller
    exhaustion is not inferred from these finite actual source effects. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceDeletionSelectorHistory (tree children intervals reverse graph : Nat) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceDeletionSelectorHistory tree children intervals reverse graph state state
  | locate {before middle after : OwnedHeap} {pred vc : Nat} {source target nextTrigger nextRoot : Int} {trigger previousRoot : Option Int}
      (head : SourceLocateNextTriggerRun tree children intervals reverse pred vc source target trigger previousRoot before nextTrigger nextRoot middle)
      (tail : SourceDeletionSelectorHistory tree children intervals reverse graph middle after) :
      SourceDeletionSelectorHistory tree children intervals reverse graph before after
  | orderedAdd {before after : OwnedHeap} {middle : Heap} {method : OrderedTreeInsertion} {source target root : Int}
      (head : SourceDefaultOrderedTreeAddRun method before.heap tree source target root middle)
      (tail : SourceDeletionSelectorHistory tree children intervals reverse graph ⟨middle, before.owners⟩ after) :
      SourceDeletionSelectorHistory tree children intervals reverse graph before after
  | supported {before middle after : OwnedHeap}
      (head : SourceMaintainedHistory tree children intervals reverse graph before middle)
      (tail : SourceDeletionSelectorHistory tree children intervals reverse graph middle after) :
      SourceDeletionSelectorHistory tree children intervals reverse graph before after

theorem sourceDeletionSelectorHistory_history {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionSelectorHistory tree children intervals reverse graph before after) :
    SourceMaintainedHistory tree children intervals reverse graph before after := by
  induction run with
  | done => exact .done _
  | locate head tail ih =>
    have history := sourceLocateNextTrigger_sourceHistory storage head
    exact sourceMaintainedHistory_trans history (ih (sourceMaintainedHistory_projection storage history))
  | orderedAdd head tail ih =>
    have history := sourceOrderedTreeAdd_maintainedHistory storage head
    exact sourceMaintainedHistory_trans (sourceMaintainedHistory_ofPrimitives history) (ih (maintainedHistory_projection storage history))
  | supported head tail ih => exact sourceMaintainedHistory_trans head (ih (sourceMaintainedHistory_projection storage head))

universe u
variable {N : Type u}

theorem sourceInitDeletionSelectors_outerMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {constructed before : OwnedHeap} {constructor : TreeConstructorLayout} {cell : Nat}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label root = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (seed : SourceInitDfsRun constructor cell layout.intervals layout.reverse (taggedNativeGraph heap layout.graph) constructed)
    (history : SourceDeletionSelectorHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (reads : SourceDefaultPayloadReads layout root source target before.heap env tree clock) :
    SourceOuterMemory layout root source target successors before env tree clock :=
  sourceInitMaintainedHistory_outerMemory treeAddress childAddress parentAddress rootLabel nativeReads seed
    (sourceDeletionSelectorHistory_history (sourceInitDfs_maintained nativeReads seed) history) graphReads reads

theorem sourceRebuildDeletionSelectors_outerMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {rebuilt before : OwnedHeap} {constructor : TreeConstructorLayout}
    {sources allsources stack visited : Nat} {order : Option Nat}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label root = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (rebuild : SourceWholeRebuildRun constructor sources layout.graph allsources stack visited layout.intervals layout.reverse order
      (taggedNativeGraph heap layout.graph) rebuilt)
    (history : SourceDeletionSelectorHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph rebuilt before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (reads : SourceDefaultPayloadReads layout root source target before.heap env tree clock) :
    SourceOuterMemory layout root source target successors before env tree clock :=
  sourceRebuildMaintainedHistory_outerMemory treeAddress childAddress parentAddress rootLabel nativeReads rebuild
    (sourceDeletionSelectorHistory_history (sourceWholeRebuild_maintained nativeReads rebuild) history) graphReads reads

end LNF.Reducible.DfsD3
