module

public import LNF.Reducible.SourceCallerEdgeOuterMemory
public import LNF.Reducible.SourceCallerDeletionReturnOperands
import LNF.Reducible.SourceCallerInsertionReturnOperands

public section

/-! Actual insertion rollback tuple and next bindings from pre-add memory.
The intermediate probe-entry semantic memory is derived by the executed add.
Full final outer memory and edge cancellation remain separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
open ReducibleFlow.Formal

theorem sourceCallerInsertionRollback_preAddOperands {V : Type u} [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {caller : SourceRedSeqStateLayout} {successors : Option V → List (Option V)}
    {original inserted captured restored after : OwnedHeap} {env : Environment}
    {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {probed : SourceTreeEnvironment (Option V)} {snapshot : DfsRestoreInputs}
    {tuple snapshotTuple childTemporary intervalTemporary pred : Nat}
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
    (returnMemory : SourceRebuildReturnMemory original tuple layout.children.tree layout.intervals layout.reverse)
    (add : SourceCallerEdgeRun .add layout.graph pred (layout.children.label (some x)) (layout.children.label (some y)) original inserted)
    (capture : SourceDfsSnapshotRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse inserted snapshot snapshotTuple captured)
    (probe : SourceInsertionLiteralRun layout none (some x) (some y) captured env tree probed)
    (restore : SourceDfsRestoreRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse snapshot childTemporary intervalTemporary probed.storage restored)
    (withdraw : SourceCallerEdgeRun .remove layout.graph pred (layout.children.label (some x)) (layout.children.label (some y)) restored after) (source target : Option V) :
    SourceRebuildReturnMemory after tuple layout.children.tree layout.intervals layout.reverse ∧
      sourceCallerDfsOperands after.heap tuple = some (layout.children.tree, layout.intervals, layout.reverse) ∧
      ∃ nextEnv, sourceDfsOuterCallEnvironment after.heap tuple layout.graph (layout.children.label source) (layout.children.label target) = some nextEnv ∧
        SourceOuterBindings nextEnv layout source target ∧
        SourceOuterBindings (bindEnvironment nextEnv "pred" (.reference pred)) layout source target := by
  have actual : SourceCallerEdgeRun .add caller.successors caller.predecessors
      (layout.children.label (some x)) (layout.children.label (some y)) original inserted := by
    simpa only [graphAddress, ← predAddress] using add
  obtain ⟨current, insertedMemory, insertedStorage, members⟩ :=
    sourceCallerEdgeRun_outerMemory callerMemory domain treeAddress childrenAddress intervalAddress reverseAddress graphAddress memory actual
  have storage : MaintainedBackendStorage inserted layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph :=
    callerGraphStorage_successors insertedStorage
  have operands := sourceCaptureInsertionRestore_returnOperands storage insertedMemory parents pre post returnMemory add capture probe restore withdraw
  obtain ⟨nextEnv, evaluated, bindings, deletionBindings⟩ := sourceCallerInsertionRollback_nextBindings storage insertedMemory parents pre post returnMemory add capture probe restore withdraw source target
  exact ⟨operands.1, operands.2, nextEnv, evaluated, bindings, deletionBindings⟩

end LNF.Reducible.DfsD3
