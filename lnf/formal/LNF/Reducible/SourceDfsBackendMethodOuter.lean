module

public import LNF.Reducible.SourceDfsBackendMethodHistory

public section

/-! Derive current D3 interface after actual Tree/DFS node and edge methods,
    supported remaining mutations and complete restores. Graph domain/payload
    is chosen only at the next call; ordinary BEFORE data/Jungle remains explicit. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceInitBackendMethods_outerMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {constructed before : OwnedHeap} {constructor : TreeConstructorLayout} {cell : Nat}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label root = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (seed : SourceInitDfsRun constructor cell layout.intervals layout.reverse (taggedNativeGraph heap layout.graph) constructed)
    (history : SourceBackendMethodHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (reads : SourceDefaultPayloadReads layout root source target before.heap env tree clock) :
    SourceOuterMemory layout root source target successors before env tree clock :=
  sourceInitTransactions_outerMemory treeAddress childAddress parentAddress rootLabel nativeReads seed
    (sourceBackendMethodHistory_transactions (sourceInitDfs_maintained nativeReads seed) history) graphReads reads

theorem sourceEmptySeedBackendMethods_outerMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {constructed before : OwnedHeap} {constructor : TreeConstructorLayout}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (seed : SourceBackendSeedRun constructor (layout.children.label root) false false layout.intervals layout.reverse
      (taggedNativeGraph heap layout.graph) constructed)
    (history : SourceBackendMethodHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (reads : SourceDefaultPayloadReads layout root source target before.heap env tree clock) :
    SourceOuterMemory layout root source target successors before env tree clock :=
  sourceEmptySeedTransactions_outerMemory treeAddress childAddress parentAddress nativeReads seed
    (sourceBackendMethodHistory_transactions (sourceEmptyBackendSeed_maintained nativeReads seed) history) graphReads reads

end LNF.Reducible.DfsD3
