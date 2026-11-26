module

import LNF.Reducible.SourceRedSeqAcceptedNextDeletion
public import LNF.Reducible.SourceRedSeqDeletionBinder
import LNF.Reducible.SourceCallerClockPayloadFrames
import LNF.Reducible.SourceDfsRestoredOuterMemory

public section

/-! Actual non-tree preparation, DFS guard and deletion callback preserve the
computed tree and clock. Fixed vertices; no desired AFTER-state premise.
Cleanup and Jungle validity remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem sourceCallerDeletionPrepareRun_currentNonTree {N : Type}
    {layout : SourceLoopLayout N} {root source target : N} {successors : N → List N}
    {before prepared : OwnedHeap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    {kind : Value} {moved : Option Nat} {snapshot : Option DfsRestoreInputs}
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (nonTree : tree.parent target ≠ some source)
    (run : SourceCallerDeletionPrepareRun layout.children.tree layout.children.dictionary layout.intervals
      layout.reverse (layout.children.label source) (layout.children.label target) before kind moved snapshot prepared) :
    prepared = before ∧ moved = none ∧ snapshot = none ∧ kind ≠ .integer 1 := by
  cases run with
  | skipped classify different => exact ⟨rfl,rfl,rfl,different⟩
  | captured classify subtree capture =>
    have actual := (sourceCallerClassifyEdge_tree_iff).mp classify
    have decoded := memory.hierarchy.hierarchy.parentReads target
    have field := memory.hierarchy.hierarchy.parentField
    simp only [sourceTreeParentRead,field] at actual
    have equal := Option.some.inj (decoded.symm.trans actual)
    have semantic : tree.parent target = some source :=
      sourceNodeValue_injective layout.children.label layout.children.label_injective
        (by simpa only [sourceNodeValue] using equal)
    exact False.elim (nonTree semantic)

private theorem outerMemory_afterDeletion {N : Type} {layout : SourceLoopLayout N}
    {root source target : N} {successors : N → List N} {before after : OwnedHeap}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N} {pred : Nat}
    (storage : CallerGraphStorage after layout.children.tree layout.children.dictionary
      layout.intervals layout.reverse layout.graph pred)
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (frame : SourceLnfDeletionFrame before after) :
    SourceOuterMemory layout root source target successors after env tree clock := by
  have treeFrame : OwnedTreeFrame before after := by
    intro address role owned member
    cases role <;> simp [StorageRole.isTree] at member
    all_goals exact frame _ _ owned (by simp [SourceLnfDeletionRegion])
  have clockFrame : CallerClockPayloadFrame before after := by
    intro address role owned member
    cases role <;> simp [CallerClockPayloadRegion] at member
    all_goals exact frame _ _ owned (by simp [SourceLnfDeletionRegion])
  have intervals := clockFrame _ _ (clockEvent_intervalOwner memory.events) trivial
  have reverse := clockFrame _ _ (clockEvent_reverseOwner memory.events) trivial
  obtain ⟨entries,order,typed⟩ := memory.events.reverseTyped
  have events : ClockEventMemory after (loopClockLayout layout) clock := by
    refine ⟨storage.core.clock, ?_, ?_, ⟨entries,order,reverse.1.trans typed⟩, ?_⟩
    · intro node
      simpa only [readSubscript,intervals.1] using memory.events.cellRead node
    · intro node
      exact (clockFrame _ _ (clockEvent_cellsOwner memory.events node) trivial).1.trans (memory.events.cells node)
    · intro stamp
      simpa only [readSubscript,reverse.1] using memory.events.reverseRead stamp
  exact ⟨storage.core.live,graphHierarchy_afterOwnedTreeFrame memory.hierarchy treeFrame,
    events,graphSource_afterPayloadFrame memory.graph (sourceLnfDeletionFrame_graph frame),
    (ownedTreeFrame_attribute treeFrame memory.hierarchy.hierarchy.children.treeOwned "virtual_root").trans memory.rootRead,
    memory.nilOnlyRoot,memory.bindings⟩

theorem sourceLnfDeletionCallbackRun_currentOuterMemory {N : Type}
    {layout : SourceLoopLayout N} {caller : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {root source target : N} {successors : N → List N} {before after : OwnedHeap}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    {x y : Int} {forward : Bool} {moved : Value} {outcome : SourceLnfDeletionOutcome}
    (callerMemory : SourceJointCallerMemory before caller)
    (treeAddress : layout.children.tree = caller.dfs.tree)
    (childrenAddress : layout.children.dictionary = caller.dfs.successors)
    (intervalAddress : layout.intervals = caller.intervals)
    (reverseAddress : layout.reverse = caller.reverse)
    (graphAddress : layout.graph = caller.successors)
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (run : SourceLnfDeletionCallbackRun (sourceJointCallerCapture caller capture)
      caller.lnf x y forward moved before after outcome) :
    SourceOuterMemory layout root source target successors after env tree clock := by
  have result := sourceLnfDeletionCallbackRun_result callerMemory.storage callerMemory.lnf run
  have finalCaller := sourceJointCallerMemory_deletion callerMemory run
  have shaped : CallerGraphStorage after layout.children.tree layout.children.dictionary
      layout.intervals layout.reverse layout.graph caller.predecessors := by
    simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress,graphAddress] using finalCaller.storage
  exact outerMemory_afterDeletion shaped memory result.2.2

theorem sourceRedSeqDeletionBinderRun_currentNonTree {N : Type}
    {layout : SourceLoopLayout N} {caller : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {root source target : N} {successors : N → List N} {before after : OwnedHeap}
    {env : Environment} {tree : HybridTree N} {clock : HybridClock N} {outcome : SourceLnfDeletionOutcome}
    (callerMemory : SourceJointCallerMemory before caller)
    (treeAddress : layout.children.tree = caller.dfs.tree)
    (childrenAddress : layout.children.dictionary = caller.dfs.successors)
    (intervalAddress : layout.intervals = caller.intervals)
    (reverseAddress : layout.reverse = caller.reverse)
    (graphAddress : layout.graph = caller.successors)
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (nonTree : tree.parent target ≠ some source)
    (run : SourceRedSeqDeletionBinderRun caller capture (layout.children.label source)
      (layout.children.label target) before after outcome) :
    SourceOuterMemory layout root source target successors after env tree clock ∧
      SourceJointCallerMemory after caller := by
  have field : readAttribute before.heap (.reference caller.dfs.tree) "succ" =
      some (.reference caller.dfs.successors) := by
    simpa only [treeAddress,childrenAddress] using memory.hierarchy.hierarchy.children.fieldRead
  cases run with
  | returned prepare dfsOperands probe lnfOperands callback =>
    have prepared := sourceCallerDeletionPrepareRun_currentNonTree memory nonTree
      (by simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress] using prepare)
    rcases prepared with ⟨rfl,rfl,rfl,different⟩
    have current := sourceDeletionWhole_currentNonTree_outerMemory memory nonTree
      (by simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress,graphAddress] using probe)
    have probed := (sourceJointCallerMemory_deletionDfs callerMemory field probe).1
    exact ⟨sourceLnfDeletionCallbackRun_currentOuterMemory probed treeAddress childrenAddress
      intervalAddress reverseAddress graphAddress current.1 callback,
      sourceJointCallerMemory_deletion probed callback⟩
  | rethrow prepare dfsOperands probe lnfOperands callback restore =>
    have prepared := sourceCallerDeletionPrepareRun_currentNonTree memory nonTree
      (by simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress] using prepare)
    rcases prepared with ⟨rfl,rfl,rfl,different⟩
    cases restore
    have current := sourceDeletionWhole_currentNonTree_outerMemory memory nonTree
      (by simpa only [treeAddress,childrenAddress,intervalAddress,reverseAddress,graphAddress] using probe)
    have probed := (sourceJointCallerMemory_deletionDfs callerMemory field probe).1
    exact ⟨sourceLnfDeletionCallbackRun_currentOuterMemory probed treeAddress childrenAddress
      intervalAddress reverseAddress graphAddress current.1 callback,
      sourceJointCallerMemory_deletion probed callback⟩

end LNF.Reducible.DfsD3
