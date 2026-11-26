module

public import LNF.Reducible.SourceCallerHierarchyNonTreeFields

public section

/-! Actual binder outcomes preserve tree/clock payloads from ordinary BEFORE
hierarchy memory. Optional snapshot restore is derived skipped, not assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

private theorem deletionFrame_treeClock {before after : OwnedHeap}
    (frame : SourceLnfDeletionFrame before after) :
    OwnedTreeFrame before after ∧ CallerClockPayloadFrame before after := by
  constructor
  · intro address role owned member
    cases role <;> simp [StorageRole.isTree] at member
    all_goals exact frame _ _ owned (by simp [SourceLnfDeletionRegion])
  · intro address role owned member
    cases role <;> simp [CallerClockPayloadRegion] at member
    all_goals exact frame _ _ owned (by simp [SourceLnfDeletionRegion])

theorem sourceRedSeqDeletionBinderRun_hierarchyNonTree_fields {N : Type}
    {layout : SourceLoopLayout N} {caller : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : N} {before after : OwnedHeap} {parentAddress : Nat}
    {tree : HybridTree N} {outcome : SourceLnfDeletionOutcome}
    (callerMemory : SourceJointCallerMemory before caller)
    (treeAddress : layout.children.tree = caller.dfs.tree)
    (childrenAddress : layout.children.dictionary = caller.dfs.successors)
    (intervalAddress : layout.intervals = caller.intervals)
    (reverseAddress : layout.reverse = caller.reverse)
    (graphAddress : layout.graph = caller.successors)
    (memory : HierarchyMemory before layout.children parentAddress tree)
    (nonTree : tree.parent target ≠ some source)
    (run : SourceRedSeqDeletionBinderRun caller capture (layout.children.label source)
      (layout.children.label target) before after outcome) : OwnedTreeFrame before after ∧ CallerClockPayloadFrame before after := by
  have field : readAttribute before.heap (.reference caller.dfs.tree) "succ" =
      some (.reference caller.dfs.successors) := by
    simpa only [treeAddress,childrenAddress] using memory.children.fieldRead
  cases run with
  | returned prepare dfsOperands probe lnfOperands callback =>
    have prepared := sourceCallerDeletionPrepareRun_hierarchyNonTree memory nonTree
      (by simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress] using prepare)
    rcases prepared with ⟨rfl,rfl,rfl,different⟩
    have probed := sourceJointCallerMemory_deletionDfs callerMemory field probe
    have result := sourceLnfDeletionCallbackRun_result probed.1.storage probed.1.lnf callback
    have first := sourceDeletionWhole_hierarchyNonTree_fields callerMemory.storage.core.live memory nonTree
      (by simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress,graphAddress] using probe)
    have second := deletionFrame_treeClock result.2.2
    exact ⟨nodeClock_ownedTreeFrame_trans first.2.1 second.1,
      storedRegionFrame_trans first.2.2 second.2⟩
  | rethrow prepare dfsOperands probe lnfOperands callback restore =>
    have prepared := sourceCallerDeletionPrepareRun_hierarchyNonTree memory nonTree
      (by simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress] using prepare)
    rcases prepared with ⟨rfl,rfl,rfl,different⟩
    cases restore
    have probed := sourceJointCallerMemory_deletionDfs callerMemory field probe
    have result := sourceLnfDeletionCallbackRun_result probed.1.storage probed.1.lnf callback
    have first := sourceDeletionWhole_hierarchyNonTree_fields callerMemory.storage.core.live memory nonTree
      (by simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress,graphAddress] using probe)
    have second := deletionFrame_treeClock result.2.2
    exact ⟨nodeClock_ownedTreeFrame_trans first.2.1 second.1,
      storedRegionFrame_trans first.2.2 second.2⟩


end LNF.Reducible.DfsD3
