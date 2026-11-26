module

public import LNF.Reducible.SourceDfsTransactionOuter

public section

/-! Exact all-field D3 conclusions after actual literal init and arbitrary
    finite supported mutation/whole-restore histories. Non-adoption is the
    actual final parent read; no unchanged after-state/interface is a premise.
    Source-history exhaustiveness remains the documented whole-row gate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {V : Type u}

theorem sourceInitTransactions_nonAdopting_allFields [DecidableEq V] {J : Jungle V} {x y : V}
    {heap : Heap} {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {constructed before : OwnedHeap} {constructor : TreeConstructorLayout} {cell : Nat}
    {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)} {after : SourceTreeEnvironment (Option V)}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label none = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (seed : SourceInitDfsRun constructor cell layout.intervals layout.reverse (taggedNativeGraph heap layout.graph) constructed)
    (history : SourceBackendTransactionHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed before)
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
    (sourceInitTransactions_outerMemory treeAddress childAddress parentAddress rootLabel nativeReads seed history graphReads reads)
    parents pre post run nonAdoption

theorem sourceInitTransactions_nonTree_allFields {J : Jungle V} {x y : V}
    {heap : Heap} {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {constructed before : OwnedHeap} {constructor : TreeConstructorLayout} {cell : Nat}
    {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)} {after : SourceTreeEnvironment (Option V)}
    {suffix : OwnedHeap → Environment → SourceTreeEnvironment (Option V) → Prop}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label none = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (seed : SourceInitDfsRun constructor cell layout.intervals layout.reverse (taggedNativeGraph heap layout.graph) constructed)
    (history : SourceBackendTransactionHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed before)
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
    (sourceInitTransactions_outerMemory treeAddress childAddress parentAddress rootLabel nativeReads seed history graphReads reads)
    parents nonTree run

end LNF.Reducible.DfsD3
