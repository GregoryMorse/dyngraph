module

public import LNF.Reducible.SourceDfsActiveInsertionStorage

public section

/-! Actual source seeds/history/private writes/restores construct current
    interface; literal insertion then produces extended history as an OUTPUT.
    Before Jungle/data reads remain ordinary inputs, not D1/D2 correctness. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceInitMaintainedHistory_outerMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {constructed before : OwnedHeap} {constructor : TreeConstructorLayout} {cell : Nat}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label root = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (seed : SourceInitDfsRun constructor cell layout.intervals layout.reverse (taggedNativeGraph heap layout.graph) constructed)
    (history : SourceMaintainedHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (reads : SourceDefaultPayloadReads layout root source target before.heap env tree clock) :
    SourceOuterMemory layout root source target successors before env tree clock := by
  have initial := sourceInitDfs_maintained nativeReads seed
  have storage := maintainedStorage_currentJoint (sourceMaintainedHistory_projection initial history) rfl graphReads
  rw [treeAddress, childAddress] at storage
  obtain ⟨attributeOrder, typed⟩ := sourceInitDfs_attributes seed
  have attributes : ∃ order, before.heap constructor.tree =
      some (.attributes (constructorAttributes constructor (layout.children.label root) false false) order) := by
    refine ⟨attributeOrder, ?_⟩
    simpa [rootLabel] using (sourceMaintainedHistory_attributeFrame initial typed history).trans typed
  have initialTypes := sourceInitDfs_dictionaryTypes seed
  have parentType := sourceMaintainedHistory_dictionaryType initialTypes.1 history
  have reverseType := sourceMaintainedHistory_dictionaryType initialTypes.2 history
  exact jointBackendStorage_outerMemory storage
    (defaultPayload_outerReads treeAddress childAddress parentAddress attributes parentType reverseType reads)

theorem sourceRebuildMaintainedHistory_outerMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {rebuilt before : OwnedHeap} {constructor : TreeConstructorLayout}
    {sources allsources stack visited : Nat} {order : Option Nat}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label root = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (rebuild : SourceWholeRebuildRun constructor sources layout.graph allsources stack visited layout.intervals layout.reverse order
      (taggedNativeGraph heap layout.graph) rebuilt)
    (history : SourceMaintainedHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph rebuilt before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (reads : SourceDefaultPayloadReads layout root source target before.heap env tree clock) :
    SourceOuterMemory layout root source target successors before env tree clock := by
  have initial := sourceWholeRebuild_maintained nativeReads rebuild
  have storage := maintainedStorage_currentJoint (sourceMaintainedHistory_projection initial history) rfl graphReads
  rw [treeAddress, childAddress] at storage
  obtain ⟨attributeOrder, typed⟩ := sourceWholeRebuild_attributes nativeReads rebuild
  have attributes : ∃ attributeOrder, before.heap constructor.tree =
      some (.attributes (constructorAttributes constructor (layout.children.label root) false false) attributeOrder) := by
    refine ⟨attributeOrder, ?_⟩
    simpa [rootLabel] using (sourceMaintainedHistory_attributeFrame initial typed history).trans typed
  have initialTypes := sourceWholeRebuild_dictionaryTypes nativeReads rebuild
  have parentType := sourceMaintainedHistory_dictionaryType initialTypes.1 history
  have reverseType := sourceMaintainedHistory_dictionaryType initialTypes.2 history
  exact jointBackendStorage_outerMemory storage
    (defaultPayload_outerReads treeAddress childAddress parentAddress attributes parentType reverseType reads)

variable {V : Type u}

theorem sourceInitMaintainedHistory_actualInsertion [DecidableEq V] {heap : Heap} {layout : SourceLoopLayout (Option V)}
    {J : Jungle V} {x y : V} {successors : Option V → List (Option V)}
    {constructed before : OwnedHeap} {constructor : TreeConstructorLayout} {cell : Nat}
    {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)} {after : SourceTreeEnvironment (Option V)}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label none = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (seed : SourceInitDfsRun constructor cell layout.intervals layout.reverse (taggedNativeGraph heap layout.graph) constructed)
    (history : SourceMaintainedHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
    (reads : SourceDefaultPayloadReads layout none (some x) (some y) before.heap env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after) :
    SourceMaintainedHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed after.storage := by
  have initial := sourceInitDfs_maintained nativeReads seed
  have current := sourceMaintainedHistory_projection initial history
  have currentMemory := sourceInitMaintainedHistory_outerMemory treeAddress childAddress parentAddress rootLabel nativeReads seed history graphReads reads
  rw [treeAddress, childAddress] at current
  have actual := sourceInsertionLiteral_sourceHistory current currentMemory parents pre post run
  rw [← treeAddress, ← childAddress] at actual
  exact sourceMaintainedHistory_trans history actual

theorem sourceRebuildMaintainedHistory_actualInsertion [DecidableEq V] {heap : Heap} {layout : SourceLoopLayout (Option V)}
    {J : Jungle V} {x y : V} {successors : Option V → List (Option V)} {rebuilt before : OwnedHeap} {constructor : TreeConstructorLayout}
    {sources allsources stack visited : Nat} {order : Option Nat}
    {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)} {after : SourceTreeEnvironment (Option V)}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label none = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (rebuild : SourceWholeRebuildRun constructor sources layout.graph allsources stack visited layout.intervals layout.reverse order
      (taggedNativeGraph heap layout.graph) rebuilt)
    (history : SourceMaintainedHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph rebuilt before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) none successors)
    (reads : SourceDefaultPayloadReads layout none (some x) (some y) before.heap env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after) :
    SourceMaintainedHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph rebuilt after.storage := by
  have initial := sourceWholeRebuild_maintained nativeReads rebuild
  have current := sourceMaintainedHistory_projection initial history
  have currentMemory := sourceRebuildMaintainedHistory_outerMemory treeAddress childAddress parentAddress rootLabel nativeReads rebuild history graphReads reads
  rw [treeAddress, childAddress] at current
  have actual := sourceInsertionLiteral_sourceHistory current currentMemory parents pre post run
  rw [← treeAddress, ← childAddress] at actual
  exact sourceMaintainedHistory_trans history actual

end LNF.Reducible.DfsD3
