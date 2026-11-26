module

public import LNF.Reducible.SourceDfsInsertionReturnFrame
public import LNF.Reducible.SourceCallerDeletionReturnOperands

@[expose] public section

/-! Protect the actual role14 rebuild tuple through capture, insertion,
restore and graph withdrawal. The semantic-memory domain is probe entry,
after caller graph insertion; deriving that entry from pre-add memory is
an explicit remaining caller-composition obligation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
open ReducibleFlow.Formal

private theorem edgeMemory {before after : OwnedHeap} {tuple tree intervals reverse succ pred : Nat}
    {method : NativeGraphSetMethod} {x y : Int}
    (memory : SourceRebuildReturnMemory before tuple tree intervals reverse)
    (run : SourceCallerEdgeRun method succ pred x y before after) :
    SourceRebuildReturnMemory after tuple tree intervals reverse := by
  exact ⟨by rw [sourceCallerEdgeRun_owners run]; exact memory.owned,
    (sourceCallerEdgeRun_nonSetFrame run _ _ memory.typed trivial).trans memory.typed⟩

private theorem operands {state : OwnedHeap} {tuple tree intervals reverse : Nat}
    (memory : SourceRebuildReturnMemory state tuple tree intervals reverse) :
    sourceCallerDfsOperands state.heap tuple = some (tree, intervals, reverse) := by
  simp [sourceCallerDfsOperands, readSubscript, memory.typed, sourceCallerDfsTuple]

theorem sourceCaptureInsertionRestore_returnOperands {V : Type u} [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {original inserted captured restored after : OwnedHeap} {env : Environment}
    {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {probed : SourceTreeEnvironment (Option V)} {snapshot : DfsRestoreInputs}
    {tuple snapshotTuple childTemporary intervalTemporary pred : Nat}
    (storage : MaintainedBackendStorage inserted layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceOuterMemory layout none (some x) (some y) successors inserted env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (returnMemory : SourceRebuildReturnMemory original tuple layout.children.tree layout.intervals layout.reverse)
    (add : SourceCallerEdgeRun .add layout.graph pred (layout.children.label (some x)) (layout.children.label (some y)) original inserted)
    (capture : SourceDfsSnapshotRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse inserted snapshot snapshotTuple captured)
    (probe : SourceInsertionLiteralRun layout none (some x) (some y) captured env tree probed)
    (restore : SourceDfsRestoreRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse snapshot childTemporary intervalTemporary probed.storage restored)
    (withdraw : SourceCallerEdgeRun .remove layout.graph pred (layout.children.label (some x)) (layout.children.label (some y)) restored after) :
    SourceRebuildReturnMemory after tuple layout.children.tree layout.intervals layout.reverse ∧
      sourceCallerDfsOperands after.heap tuple = some (layout.children.tree, layout.intervals, layout.reverse) := by
  have insertedMemory := edgeMemory returnMemory add
  have captureFrame := sourceDfsSnapshot_ownedFrame storage capture tuple (.privateStorage 14) insertedMemory.owned trivial
  have capturedMemory : SourceRebuildReturnMemory captured tuple layout.children.tree layout.intervals layout.reverse :=
    ⟨captureFrame.2.trans insertedMemory.owned, captureFrame.1.trans insertedMemory.typed⟩
  have capturedStorage := sourceDfsSnapshot_maintained storage capture
  have probeMemory := sourceDfsSnapshot_outerMemory storage memory capture
  have frame := insertionReturn_sourceInsertionLiteral_graphFrame capturedStorage probeMemory parents pre post probe
    tuple (.privateStorage 14) capturedMemory.owned (by simp [InsertionReturnRegion])
  have probedMemory : SourceRebuildReturnMemory probed.storage tuple layout.children.tree layout.intervals layout.reverse :=
    ⟨frame.2.trans capturedMemory.owned, frame.1.trans capturedMemory.typed⟩
  have history := sourceInsertionLiteral_sourceHistory capturedStorage probeMemory parents pre post probe
  have probedStorage := sourceMaintainedHistory_projection capturedStorage history
  have restoredFrame := sourceDfsRestore_privateFrame probedStorage restore tuple 14 probedMemory.owned
  have restoredMemory : SourceRebuildReturnMemory restored tuple layout.children.tree layout.intervals layout.reverse :=
    ⟨restoredFrame.2.trans probedMemory.owned, restoredFrame.1.trans probedMemory.typed⟩
  have finalMemory := edgeMemory restoredMemory withdraw
  exact ⟨finalMemory, operands finalMemory⟩

theorem sourceCallerInsertionRollback_nextBindings {V : Type u} [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {original inserted captured restored after : OwnedHeap} {env : Environment}
    {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {probed : SourceTreeEnvironment (Option V)} {snapshot : DfsRestoreInputs}
    {tuple snapshotTuple childTemporary intervalTemporary pred : Nat}
    (storage : MaintainedBackendStorage inserted layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceOuterMemory layout none (some x) (some y) successors inserted env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (returnMemory : SourceRebuildReturnMemory original tuple layout.children.tree layout.intervals layout.reverse)
    (add : SourceCallerEdgeRun .add layout.graph pred (layout.children.label (some x)) (layout.children.label (some y)) original inserted)
    (capture : SourceDfsSnapshotRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse inserted snapshot snapshotTuple captured)
    (probe : SourceInsertionLiteralRun layout none (some x) (some y) captured env tree probed)
    (restore : SourceDfsRestoreRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse snapshot childTemporary intervalTemporary probed.storage restored)
    (withdraw : SourceCallerEdgeRun .remove layout.graph pred (layout.children.label (some x)) (layout.children.label (some y)) restored after)
    (source target : Option V) :
    ∃ nextEnv, sourceDfsOuterCallEnvironment after.heap tuple layout.graph (layout.children.label source) (layout.children.label target) = some nextEnv ∧
      SourceOuterBindings nextEnv layout source target ∧
      SourceOuterBindings (bindEnvironment nextEnv "pred" (.reference pred)) layout source target := by
  have current := (sourceCaptureInsertionRestore_returnOperands storage memory parents pre post returnMemory add capture probe restore withdraw).2
  have evaluated : ∃ nextEnv, sourceDfsOuterCallEnvironment after.heap tuple layout.graph
      (layout.children.label source) (layout.children.label target) = some nextEnv := by
    simp [sourceDfsOuterCallEnvironment, current]
  obtain ⟨nextEnv, run⟩ := evaluated
  exact ⟨nextEnv, run, sourceDfsOuterCallEnvironment_bindings current run,
    sourceDfsOuterCallEnvironment_deletionBindings current run⟩

end LNF.Reducible.DfsD3
