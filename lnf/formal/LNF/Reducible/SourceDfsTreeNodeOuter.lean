module

public import LNF.Reducible.SourceDfsTreeNodeHistory

public section

/-! Actual source node-method traces, restores and supported remaining primitive
    chunks derive the next-call interface from literal constructor provenance.
    No precompiled node-method history or current ownership/interface certificate
    is an input. Whole source/domain acceptance remains separately reviewed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceInitTreeNodes_outerMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {constructed before : OwnedHeap} {constructor : TreeConstructorLayout} {cell : Nat}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label root = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (seed : SourceInitDfsRun constructor cell layout.intervals layout.reverse (taggedNativeGraph heap layout.graph) constructed)
    (history : SourceDefaultTreeNodeHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (reads : SourceDefaultPayloadReads layout root source target before.heap env tree clock) :
    SourceOuterMemory layout root source target successors before env tree clock :=
  sourceInitTransactions_outerMemory treeAddress childAddress parentAddress rootLabel nativeReads seed
    (sourceTreeNodeHistory_transactions (sourceInitDfs_maintained nativeReads seed) history) graphReads reads

theorem sourceEmptySeedTreeNodes_outerMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {constructed before : OwnedHeap} {constructor : TreeConstructorLayout}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (seed : SourceBackendSeedRun constructor (layout.children.label root) false false layout.intervals layout.reverse
      (taggedNativeGraph heap layout.graph) constructed)
    (history : SourceDefaultTreeNodeHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (reads : SourceDefaultPayloadReads layout root source target before.heap env tree clock) :
    SourceOuterMemory layout root source target successors before env tree clock :=
  sourceEmptySeedTransactions_outerMemory treeAddress childAddress parentAddress nativeReads seed
    (sourceTreeNodeHistory_transactions (sourceEmptyBackendSeed_maintained nativeReads seed) history) graphReads reads

theorem sourceInitTreeNodes_defaultFlags {heap : Heap} {constructed after : OwnedHeap} {constructor : TreeConstructorLayout}
    {cell intervals reverse graph : Nat}
    (nativeReads : NativeGraphInputReads heap graph)
    (seed : SourceInitDfsRun constructor cell intervals reverse (taggedNativeGraph heap graph) constructed)
    (history : SourceDefaultTreeNodeHistory constructor.tree constructor.successors intervals reverse graph constructed after) :
    readAttribute after.heap (.reference constructor.tree) "use_depth" = some (.boolean false) ∧
      readAttribute after.heap (.reference constructor.tree) "check_validity" = some (.boolean false) ∧
      readAttribute after.heap (.reference constructor.tree) "level" = none :=
  sourceInitTransactions_defaultFlags seed
    (sourceTreeNodeHistory_transactions (sourceInitDfs_maintained nativeReads seed) history)

variable {V : Type u}

theorem sourceInitTreeNodes_nonAdopting_allFields [DecidableEq V] {J : Jungle V} {x y : V}
    {heap : Heap} {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {constructed before : OwnedHeap} {constructor : TreeConstructorLayout} {cell : Nat}
    {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)} {after : SourceTreeEnvironment (Option V)}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label none = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (seed : SourceInitDfsRun constructor cell layout.intervals layout.reverse (taggedNativeGraph heap layout.graph) constructed)
    (history : SourceDefaultTreeNodeHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
    (reads : SourceDefaultPayloadReads layout none (some x) (some y) before.heap env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after)
    (nonAdoption : sourceTreeParentRead after.storage.heap (.reference layout.children.tree)
      (.integer (layout.children.label (some y))) ≠ some (.integer (layout.children.label (some x)))) :
    ExistingObjectFrame before.heap after.storage.heap ∧
      (∀ name ∈ treeFields, readAttribute after.storage.heap (.reference layout.children.tree) name =
        readAttribute before.heap (.reference layout.children.tree) name) ∧
      (∀ address object, before.heap address = some object → ∀ key,
        readSubscript after.storage.heap (.reference address) key = readSubscript before.heap (.reference address) key) :=
  sourceInsertionLiteral_nonAdopting_allFields
    (sourceInitTreeNodes_outerMemory treeAddress childAddress parentAddress rootLabel nativeReads seed history graphReads reads)
    parents pre post run nonAdoption

theorem sourceInitTreeNodes_nonTree_allFields {J : Jungle V} {x y : V}
    {heap : Heap} {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {constructed before : OwnedHeap} {constructor : TreeConstructorLayout} {cell : Nat}
    {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)} {after : SourceTreeEnvironment (Option V)}
    {suffix : OwnedHeap → Environment → SourceTreeEnvironment (Option V) → Prop}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label none = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (seed : SourceInitDfsRun constructor cell layout.intervals layout.reverse (taggedNativeGraph heap layout.graph) constructed)
    (history : SourceDefaultTreeNodeHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
    (reads : SourceDefaultPayloadReads layout none (some x) (some y) before.heap env tree clock)
    (parents : tree.parent = jungleSourceParent J) (nonTree : ¬ J.realTreeEdge x y)
    (run : SourceDeletionLiteralRun layout suffix before env tree after) :
    ExistingObjectFrame before.heap after.storage.heap ∧
      (∀ name ∈ treeFields, readAttribute after.storage.heap (.reference layout.children.tree) name =
        readAttribute before.heap (.reference layout.children.tree) name) ∧
      (∀ address object, before.heap address = some object → ∀ key,
        readSubscript after.storage.heap (.reference address) key = readSubscript before.heap (.reference address) key) :=
  sourceDeletionLiteral_nonTree_allFields
    (sourceInitTreeNodes_outerMemory treeAddress childAddress parentAddress rootLabel nativeReads seed history graphReads reads)
    parents nonTree run

end LNF.Reducible.DfsD3
