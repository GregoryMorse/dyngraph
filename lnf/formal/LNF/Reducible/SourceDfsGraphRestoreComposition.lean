module

public import LNF.Reducible.SourceDfsCallerReadFrames

public section

/-! Actual capture/probe/restore derives original DFS data AND graph frames
    and current BOTH registries. No unchanged-after or future caller storage
    is an input. Complete caller rejection/LNF/node/UF paths remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u

theorem sourceCaptureDeletionRestore_graphData {before captured probed after : OwnedHeap}
    {tree children intervals reverse graph pred tuple childTemporary intervalTemporary : Nat} {source target : Int}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (capture : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple captured)
    (probe : SourceDeletionWholeRun tree children intervals reverse graph pred source target captured probed)
    (restore : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary probed after) :
    DfsSnapshotReads after.heap tree children intervals reverse data ∧ after.heap tree = before.heap tree ∧
      GraphPayloadFrame before after ∧ CallerGraphStorage after tree children intervals reverse graph pred := by
  have initial := callerGraphStorage_successors storage
  have capturedStorage := sourceDfsSnapshot_maintained initial capture
  have captureHistory := sourceDfsSnapshot_history initial capture
  have childField := sourcePrimitiveHistory_succField initial (sourceDfsSnapshot_childField capture) captureHistory
  have first := sourceDfsSnapshot_graphFrame initial capture
  have second := sourceDeletionWhole_graphFrame capturedStorage childField probe
  have probedStorage := deletionEffect_storage capturedStorage (sourceDeletionWhole_effect capturedStorage probe)
  have third := sourceDfsRestore_graphFrame probedStorage restore
  have frame := graphPayloadFrame_trans first (graphPayloadFrame_trans second third)
  have current := sourceDfsRestore_maintained probedStorage restore
  have original := sourceCaptureDeletionRestore_originalData initial reads capture probe restore
  exact ⟨original.1, original.2, frame,
    ⟨current.core, graphPayloadFrame_registry storage.successors frame, graphPayloadFrame_registry storage.predecessors frame⟩⟩

variable {V : Type u}

theorem sourceCaptureInsertionRestore_graphData [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before captured after : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {probed : SourceTreeEnvironment (Option V)} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    {pred tuple childTemporary intervalTemporary : Nat}
    (storage : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred)
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (reads : DfsSnapshotReads before.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data)
    (capture : SourceDfsSnapshotRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse before snapshot tuple captured)
    (probe : SourceInsertionLiteralRun layout none (some x) (some y) captured env tree probed)
    (restore : SourceDfsRestoreRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse snapshot
      childTemporary intervalTemporary probed.storage after) :
    DfsSnapshotReads after.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data ∧
      after.heap layout.children.tree = before.heap layout.children.tree ∧ GraphPayloadFrame before after ∧
      CallerGraphStorage after layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
  have initial := callerGraphStorage_successors storage
  have capturedStorage := sourceDfsSnapshot_maintained initial capture
  have capturedMemory := sourceDfsSnapshot_outerMemory initial memory capture
  have first := sourceDfsSnapshot_graphFrame initial capture
  have second := sourceInsertionLiteral_graphFrame capturedStorage capturedMemory parents pre post probe
  have probedStorage := sourceMaintainedHistory_projection capturedStorage
    (sourceInsertionLiteral_sourceHistory capturedStorage capturedMemory parents pre post probe)
  have third := sourceDfsRestore_graphFrame probedStorage restore
  have frame := graphPayloadFrame_trans first (graphPayloadFrame_trans second third)
  have current := sourceDfsRestore_maintained probedStorage restore
  have original := sourceCaptureInsertionRestore_originalData initial memory parents pre post reads capture probe restore
  exact ⟨original.1, original.2, frame,
    ⟨current.core, graphPayloadFrame_registry storage.successors frame, graphPayloadFrame_registry storage.predecessors frame⟩⟩

end LNF.Reducible.DfsD3
