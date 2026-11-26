module

public import LNF.Reducible.SourceDfsRebuildRun

public section

/-! Current D3 interface from actual finite normal rebuild and subsequent
    source graph/backend/restore history. Ordinary BEFORE Jungle/payload/graph
    decoding remains explicit; no desired current/after interface supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceWholeRebuild_currentOuterMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before : OwnedHeap} {constructor : TreeConstructorLayout}
    {sources allsources stack visited : Nat} {order : Option Nat}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label root = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (rebuild : SourceWholeRebuildRun constructor sources layout.graph allsources stack visited layout.intervals layout.reverse order
      (taggedNativeGraph heap layout.graph) before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (reads : SourceDefaultPayloadReads layout root source target before.heap env tree clock) :
    SourceOuterMemory layout root source target successors before env tree clock := by
  have storage := maintainedStorage_currentJoint (sourceWholeRebuild_maintained nativeReads rebuild) rfl graphReads
  rw [treeAddress, childAddress] at storage
  have attributes : ∃ attributeOrder, before.heap constructor.tree =
      some (.attributes (constructorAttributes constructor (layout.children.label root) false false) attributeOrder) := by
    simpa [rootLabel] using sourceWholeRebuild_attributes nativeReads rebuild
  have types := sourceWholeRebuild_dictionaryTypes nativeReads rebuild
  exact jointBackendStorage_outerMemory storage
    (defaultPayload_outerReads treeAddress childAddress parentAddress attributes types.1 types.2 reads)

theorem sourceWholeRebuild_graphHistoryOuterMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {rebuilt before : OwnedHeap} {constructor : TreeConstructorLayout}
    {sources allsources stack visited : Nat} {order : Option Nat}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label root = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (rebuild : SourceWholeRebuildRun constructor sources layout.graph allsources stack visited layout.intervals layout.reverse order
      (taggedNativeGraph heap layout.graph) rebuilt)
    (history : SourceGraphBackendHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph rebuilt before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (reads : SourceDefaultPayloadReads layout root source target before.heap env tree clock) :
    SourceOuterMemory layout root source target successors before env tree clock := by
  have initial := sourceWholeRebuild_maintained nativeReads rebuild
  have transactions := sourceGraphBackendHistory_transactions initial history
  have storage := maintainedStorage_currentJoint (sourceBackendTransactions_projection initial transactions) rfl graphReads
  rw [treeAddress, childAddress] at storage
  obtain ⟨attributeOrder, typed⟩ := sourceWholeRebuild_attributes nativeReads rebuild
  have attributes : ∃ attributeOrder, before.heap constructor.tree =
      some (.attributes (constructorAttributes constructor (layout.children.label root) false false) attributeOrder) := by
    refine ⟨attributeOrder, ?_⟩
    simpa [rootLabel] using (sourceBackendTransactions_attributeFrame typed transactions).trans typed
  have initialTypes := sourceWholeRebuild_dictionaryTypes nativeReads rebuild
  have parentType := sourceBackendTransactions_dictionaryType initialTypes.1 transactions
  have reverseType := sourceBackendTransactions_dictionaryType initialTypes.2 transactions
  exact jointBackendStorage_outerMemory storage
    (defaultPayload_outerReads treeAddress childAddress parentAddress attributes parentType reverseType reads)

end LNF.Reducible.DfsD3
