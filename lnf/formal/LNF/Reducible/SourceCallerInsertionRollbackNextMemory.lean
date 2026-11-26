module

public import LNF.Reducible.SourceCallerInsertionRollbackCurrentJungle
public import LNF.Reducible.SourceCallerDeletionReturnOperands
import LNF.Reducible.SourceCallerInsertionPreAddOperands

public section

/-! Full next insertion/deletion memory after actual insertion rollback.
Current graph order and restored row addresses derive from the final heap;
the next environment derives from actual role14 tuple operand evaluation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
open ReducibleFlow.Formal

theorem sourceCallerInsertionRollback_nextMemory {V : Type u} [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout} {successors : Option V → List (Option V)}
    {original inserted captured restored after : OwnedHeap} {env : Environment}
    {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {probed : SourceTreeEnvironment (Option V)} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    {tuple snapshotTuple childTemporary intervalTemporary pred successor predecessor : Nat}
    (callerMemory : SourceJointCallerMemory original caller)
    (domain : SourceCallerGraphDomain original caller)
    (treeAddress : caller.dfs.tree = layout.children.tree)
    (childrenAddress : caller.dfs.successors = layout.children.dictionary)
    (intervalAddress : caller.intervals = layout.intervals)
    (reverseAddress : caller.reverse = layout.reverse)
    (graphAddress : caller.successors = layout.graph)
    (predAddress : pred = caller.predecessors)
    (memory : SourceOuterMemory layout none (some x) (some y) successors original env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (reads : DfsSnapshotReads original.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data)
    (mode : readAttribute original.heap (.reference layout.children.tree) "use_depth" = some (.boolean false) →
      readAttribute original.heap (.reference layout.children.tree) "level" = none)
    (successorRead : readSubscript original.heap (.reference layout.graph) (.integer (layout.children.label (some x))) = some (.reference successor))
    (predecessorRead : readSubscript original.heap (.reference pred) (.integer (layout.children.label (some y))) = some (.reference predecessor))
    (successorAbsent : nativeIntSetContains original.heap (.reference successor) (layout.children.label (some y)) = some false)
    (predecessorAbsent : nativeIntSetContains original.heap (.reference predecessor) (layout.children.label (some x)) = some false)
    (tupleMemory : SourceRebuildReturnMemory original tuple layout.children.tree layout.intervals layout.reverse)
    (add : SourceCallerEdgeRun .add layout.graph pred (layout.children.label (some x)) (layout.children.label (some y)) original inserted)
    (capture : SourceDfsSnapshotRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse inserted snapshot snapshotTuple captured)
    (probe : SourceInsertionLiteralRun layout none (some x) (some y) captured env tree probed)
    (restore : SourceDfsRestoreRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse snapshot childTemporary intervalTemporary probed.storage restored)
    (withdraw : SourceCallerEdgeRun .remove layout.graph pred (layout.children.label (some x)) (layout.children.label (some y)) restored after) (nextSource nextTarget : V) :
    ∃ childCell intervalCell : Option V → Nat, ∃ current : Option V → List (Option V), ∃ nextEnv,
      sourceDfsOuterCallEnvironment after.heap tuple layout.graph
        (layout.children.label (some nextSource)) (layout.children.label (some nextTarget)) = some nextEnv ∧
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
        current after nextEnv tree clock ∧
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
        current after (bindEnvironment nextEnv "pred" (.reference pred)) tree clock ∧
      (∀ a b : V, some b ∈ current (some a) ↔ some b ∈ successors (some a)) ∧
      tree.parent = jungleSourceParent J ∧ clock.pre = J.pre ∧ clock.post = J.post ∧
      SourceRebuildReturnMemory after tuple layout.children.tree layout.intervals layout.reverse ∧
      CallerGraphStorage after layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
  obtain ⟨childCell, intervalCell, current, finalMemory, members, finalParents, finalPre, finalPost, finalStorage⟩ :=
    sourceCallerInsertionRollback_currentJungle callerMemory domain treeAddress childrenAddress intervalAddress reverseAddress graphAddress predAddress
      memory parents pre post reads mode successorRead predecessorRead successorAbsent predecessorAbsent add capture probe restore withdraw
  obtain ⟨finalTuple, currentOperands, nextEnv, evaluated, bindings, deletionBindings⟩ :=
    sourceCallerInsertionRollback_preAddOperands callerMemory domain treeAddress childrenAddress intervalAddress reverseAddress graphAddress predAddress
      memory parents pre post tupleMemory add capture probe restore withdraw (some nextSource) (some nextTarget)
  have nextMemory : SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
      current after nextEnv tree clock :=
    ⟨finalMemory.live, finalMemory.hierarchy, finalMemory.events, finalMemory.graph, finalMemory.rootRead, finalMemory.nilOnlyRoot, ⟨bindings.tree, bindings.graph, bindings.intervals, bindings.reverse, bindings.source, bindings.target⟩⟩
  have deletionMemory : SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some nextSource) (some nextTarget)
      current after (bindEnvironment nextEnv "pred" (.reference pred)) tree clock :=
    ⟨finalMemory.live, finalMemory.hierarchy, finalMemory.events, finalMemory.graph, finalMemory.rootRead, finalMemory.nilOnlyRoot, ⟨deletionBindings.tree, deletionBindings.graph, deletionBindings.intervals, deletionBindings.reverse, deletionBindings.source, deletionBindings.target⟩⟩
  exact ⟨childCell, intervalCell, current, nextEnv, evaluated, nextMemory, deletionMemory,
    members, finalParents, finalPre, finalPost, finalTuple, finalStorage⟩

end LNF.Reducible.DfsD3
