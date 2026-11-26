module

public import LNF.Reducible.SourceDfsTransactionHistory

public section

/-! Literal init_dfs or empty do_dfs seed, arbitrary finite supported updates
    and whole restores construct the next-call interface. No graph view is
    needed at intermediate restores, and no restored snapshot equality is an
    input. Default flags/absence and parent/reverse typing are derived. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceInitTransactions_attributes {initial constructed after : OwnedHeap} {constructor : TreeConstructorLayout}
    {cell intervals reverse graph : Nat}
    (seed : SourceInitDfsRun constructor cell intervals reverse initial constructed)
    (history : SourceBackendTransactionHistory constructor.tree constructor.successors intervals reverse graph constructed after) :
    ∃ order, after.heap constructor.tree = some (.attributes (constructorAttributes constructor 0 false false) order) := by
  obtain ⟨order, typed⟩ := sourceInitDfs_attributes seed
  exact ⟨order, (sourceBackendTransactions_attributeFrame typed history).trans typed⟩

theorem sourceInitTransactions_dictionaryTypes {initial constructed after : OwnedHeap} {constructor : TreeConstructorLayout}
    {cell intervals reverse graph : Nat}
    (seed : SourceInitDfsRun constructor cell intervals reverse initial constructed)
    (history : SourceBackendTransactionHistory constructor.tree constructor.successors intervals reverse graph constructed after) :
    (∃ entries order, after.heap constructor.parents = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap reverse = some (.dictionary entries order)) := by
  obtain ⟨parents, rev⟩ := sourceInitDfs_dictionaryTypes seed
  exact ⟨sourceBackendTransactions_dictionaryType parents history, sourceBackendTransactions_dictionaryType rev history⟩

theorem sourceEmptySeedTransactions_attributes {initial constructed after : OwnedHeap} {constructor : TreeConstructorLayout}
    {root : Int} {check depth : Bool} {intervals reverse graph : Nat}
    (seed : SourceBackendSeedRun constructor root check depth intervals reverse initial constructed)
    (history : SourceBackendTransactionHistory constructor.tree constructor.successors intervals reverse graph constructed after) :
    ∃ order, after.heap constructor.tree = some (.attributes (constructorAttributes constructor root check depth) order) := by
  obtain ⟨order, typed⟩ := sourceBackendSeed_attributes seed
  exact ⟨order, (sourceBackendTransactions_attributeFrame typed history).trans typed⟩

theorem sourceEmptySeedTransactions_dictionaryTypes {initial constructed after : OwnedHeap} {constructor : TreeConstructorLayout}
    {root : Int} {check depth : Bool} {intervals reverse graph : Nat}
    (seed : SourceBackendSeedRun constructor root check depth intervals reverse initial constructed)
    (history : SourceBackendTransactionHistory constructor.tree constructor.successors intervals reverse graph constructed after) :
    (∃ entries order, after.heap constructor.parents = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap reverse = some (.dictionary entries order)) := by
  obtain ⟨parents, rev⟩ := sourceBackendSeed_dictionaryTypes seed
  exact ⟨sourceBackendTransactions_dictionaryType parents history, sourceBackendTransactions_dictionaryType rev history⟩

theorem sourceInitTransactions_outerMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {constructed before : OwnedHeap} {constructor : TreeConstructorLayout} {cell : Nat}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent) (rootLabel : layout.children.label root = 0)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (seed : SourceInitDfsRun constructor cell layout.intervals layout.reverse (taggedNativeGraph heap layout.graph) constructed)
    (history : SourceBackendTransactionHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (reads : SourceDefaultPayloadReads layout root source target before.heap env tree clock) :
    SourceOuterMemory layout root source target successors before env tree clock := by
  have storage := maintainedStorage_currentJoint
    (sourceBackendTransactions_projection (sourceInitDfs_maintained nativeReads seed) history) rfl graphReads
  rw [treeAddress, childAddress] at storage
  have attrs : ∃ order, before.heap constructor.tree =
      some (.attributes (constructorAttributes constructor (layout.children.label root) false false) order) := by
    simpa [rootLabel] using sourceInitTransactions_attributes seed history
  have types := sourceInitTransactions_dictionaryTypes seed history
  exact jointBackendStorage_outerMemory storage
    (defaultPayload_outerReads treeAddress childAddress parentAddress attrs types.1 types.2 reads)

theorem sourceEmptySeedTransactions_outerMemory {heap : Heap} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {constructed before : OwnedHeap} {constructor : TreeConstructorLayout} {check : Bool}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (treeAddress : constructor.tree = layout.children.tree) (childAddress : constructor.successors = layout.children.dictionary)
    (parentAddress : constructor.parents = layout.parent)
    (nativeReads : NativeGraphInputReads heap layout.graph)
    (seed : SourceBackendSeedRun constructor (layout.children.label root) check false layout.intervals layout.reverse
      (taggedNativeGraph heap layout.graph) constructed)
    (history : SourceBackendTransactionHistory constructor.tree constructor.successors layout.intervals layout.reverse layout.graph constructed before)
    (graphReads : GraphInputReads before.heap (loopGraphLayout layout) root successors)
    (reads : SourceDefaultPayloadReads layout root source target before.heap env tree clock) :
    SourceOuterMemory layout root source target successors before env tree clock := by
  have storage := maintainedStorage_currentJoint
    (sourceBackendTransactions_projection (sourceEmptyBackendSeed_maintained nativeReads seed) history) rfl graphReads
  rw [treeAddress, childAddress] at storage
  have attrs := sourceEmptySeedTransactions_attributes seed history
  have types := sourceEmptySeedTransactions_dictionaryTypes seed history
  exact jointBackendStorage_outerMemory storage
    (defaultPayload_outerReads treeAddress childAddress parentAddress attrs types.1 types.2 reads)

theorem sourceInitTransactions_defaultFlags {initial constructed after : OwnedHeap} {constructor : TreeConstructorLayout}
    {cell intervals reverse graph : Nat}
    (seed : SourceInitDfsRun constructor cell intervals reverse initial constructed)
    (history : SourceBackendTransactionHistory constructor.tree constructor.successors intervals reverse graph constructed after) :
    readAttribute after.heap (.reference constructor.tree) "use_depth" = some (.boolean false) ∧
      readAttribute after.heap (.reference constructor.tree) "check_validity" = some (.boolean false) ∧
      readAttribute after.heap (.reference constructor.tree) "level" = none := by
  obtain ⟨order, typed⟩ := sourceInitTransactions_attributes seed history
  simp [readAttribute, typed, constructorAttributes, attributePut]

theorem sourceEmptySeedTransactions_defaultFlags {initial constructed after : OwnedHeap} {constructor : TreeConstructorLayout}
    {root : Int} {intervals reverse graph : Nat}
    (seed : SourceBackendSeedRun constructor root false false intervals reverse initial constructed)
    (history : SourceBackendTransactionHistory constructor.tree constructor.successors intervals reverse graph constructed after) :
    readAttribute after.heap (.reference constructor.tree) "use_depth" = some (.boolean false) ∧
      readAttribute after.heap (.reference constructor.tree) "check_validity" = some (.boolean false) ∧
      readAttribute after.heap (.reference constructor.tree) "level" = none := by
  obtain ⟨order, typed⟩ := sourceEmptySeedTransactions_attributes seed history
  simp [readAttribute, typed, constructorAttributes, attributePut]

end LNF.Reducible.DfsD3
