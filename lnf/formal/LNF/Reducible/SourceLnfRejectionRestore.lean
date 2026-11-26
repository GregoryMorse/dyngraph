module

public import LNF.Reducible.SourceLnfRejectionEffects
import LNF.Reducible.SourceDfsRestoreTargetData
import LNF.Reducible.SourceDfsRestoreTargetFrames

public section

/-! Current restore metadata is derived from before data plus the actual
    callback's heap/owner/live effects. Join capture/probe/callback/restore
    without an after interface or unchanged-after certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceLnfTreeFields_afterFrame {before after : OwnedHeap} {tree : Nat}
    (registry : TreeFieldRegistry before tree) (frame : ExistingObjectFrame before.heap after.heap)
    (owners : ∀ address role, before.owners address = some role → after.owners address = some role) : TreeFieldRegistry after tree := by
  obtain ⟨entries, order, typed⟩ := registry.attributes
  have treeFrame := frame _ _ typed
  refine ⟨owners _ _ registry.owned, ⟨entries, order, treeFrame.trans typed⟩, ?_⟩
  intro name role declared receiver read
  have original : readAttribute before.heap (.reference tree) name = some receiver := by simpa [readAttribute, treeFrame] using read
  obtain ⟨address, reference, owned⟩ := registry.fields name role declared receiver original
  exact ⟨address, reference, owners _ _ owned⟩

theorem sourceLnfChildren_afterFrame {before after : OwnedHeap} {receiver : Value}
    (registry : ChildCellRegistry before receiver) (frame : ExistingObjectFrame before.heap after.heap)
    (owners : ∀ address role, before.owners address = some role → after.owners address = some role) : ChildCellRegistry after receiver := by
  obtain ⟨address, entries, order, reference, typed, owned⟩ := registry.dictionary
  have dictionaryFrame := frame _ _ typed
  refine ⟨⟨address, entries, order, reference, dictionaryFrame.trans typed, owners _ _ owned⟩, ?_⟩
  intro node value read
  have original : readSubscript before.heap receiver (.integer node) = some value := by
    simpa [reference, readSubscript, dictionaryFrame] using read
  obtain ⟨cell, values, cellReference, cellOwned, cellTyped⟩ := registry.cells node value original
  exact ⟨cell, values, cellReference, owners _ _ cellOwned, (frame _ _ cellTyped).trans cellTyped⟩

@[expose] def sourceLnfClock_afterFrame {before after : OwnedHeap} {intervals reverse : Value}
    (storage : TimestampStorage before.owners before.heap intervals reverse) (frame : ExistingObjectFrame before.heap after.heap)
    (owners : ∀ address role, before.owners address = some role → after.owners address = some role) :
    TimestampStorage after.owners after.heap intervals reverse where
  intervalAddress := storage.intervalAddress
  intervalReference := storage.intervalReference
  intervalOwned := owners _ _ storage.intervalOwned
  intervalEntries := storage.intervalEntries
  intervalOrder := storage.intervalOrder
  intervalHeap := (frame _ _ storage.intervalHeap).trans storage.intervalHeap
  reverseAddress := storage.reverseAddress
  reverseReference := storage.reverseReference
  reverseOwned := owners _ _ storage.reverseOwned
  cellsOwned := by
    intro node cell read
    have original : readSubscript before.heap intervals (.integer node) = some cell := by
      simpa [storage.intervalReference, readSubscript, frame _ _ storage.intervalHeap] using read
    obtain ⟨address, reference, owned⟩ := storage.cellsOwned node cell original
    exact ⟨address, reference, owners _ _ owned⟩

theorem sourceLnfDeletionReject_callerStorage {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {tree children intervals reverse succ pred : Nat}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceLnfDeletionRejectRun capture args before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ GraphPayloadFrame before after := by
  have live := storage.core.live
  have frame := sourceLnfDeletionRejectRun_originalFields live run
  have owners := sourceLnfDeletionReject_oldOwners live run
  have allFrame := sourceLnfDeletionReject_ownedFrame live run
  have graphFrame : GraphPayloadFrame before after := fun address role owned member => allFrame address role owned trivial
  obtain ⟨clock⟩ := storage.core.clock
  exact ⟨⟨⟨sourceLnfDeletionReject_live live run, sourceLnfTreeFields_afterFrame storage.core.fields frame owners,
    sourceLnfChildren_afterFrame storage.core.children frame owners, ⟨sourceLnfClock_afterFrame clock frame owners⟩⟩,
    graphPayloadFrame_registry storage.successors graphFrame, graphPayloadFrame_registry storage.predecessors graphFrame⟩, graphFrame⟩

theorem sourceCaptureDeletionCallbackRestore_originalData {before captured probed rejected after : OwnedHeap}
    {tree children intervals reverse graph pred tuple childTemporary intervalTemporary : Nat}
    {capture : SourceLnfClosureCapture} {args : SourceLnfDeletionArguments} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (save : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple captured)
    (probe : SourceDeletionWholeRun tree children intervals reverse graph pred args.source args.target captured probed)
    (callback : SourceLnfDeletionRejectRun capture args probed rejected)
    (restore : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary rejected after) :
    DfsSnapshotReads after.heap tree children intervals reverse data ∧ after.heap tree = before.heap tree ∧
      GraphPayloadFrame before after ∧ CallerGraphStorage after tree children intervals reverse graph pred := by
  have initial := callerGraphStorage_successors storage
  have history := sourceDfsSnapshot_history initial save
  have capturedStorage := sourceDfsSnapshot_maintained initial save
  have childField := sourcePrimitiveHistory_succField initial (sourceDfsSnapshot_childField save) history
  have saved := sourceDfsSnapshot_savedMemory initial save
  have contents := sourceDfsSnapshot_contents reads save
  have preserved := sourceDeletionWhole_snapshotContents capturedStorage childField saved contents probe
  have probedStorage := deletionEffect_storage capturedStorage (sourceDeletionWhole_effect capturedStorage probe)
  have f1 := sourceDfsSnapshot_graphFrame initial save
  have f2 := sourceDeletionWhole_graphFrame capturedStorage childField probe
  have beforeGraph := graphPayloadFrame_trans f1 f2
  have currentCaller : CallerGraphStorage probed tree children intervals reverse graph pred :=
    ⟨probedStorage.core, graphPayloadFrame_registry storage.successors beforeGraph, graphPayloadFrame_registry storage.predecessors beforeGraph⟩
  have rejection := sourceLnfDeletionReject_callerStorage currentCaller callback
  have rejectedStorage := callerGraphStorage_successors rejection.1
  have rejectedSaved := sourceLnfDeletionReject_savedMemory probedStorage.core.live preserved.2 callback
  have rejectedContents := sourceLnfDeletionRejectRun_snapshotContents probedStorage.core.live preserved.1 callback
  obtain ⟨treeEntries, treeOrder, treeTyped⟩ := reads.treeTyped
  have captureFrame := sourceDfsSnapshot_existingFrame save _ _ treeTyped
  have probeFrame := sourceMaintainedHistory_attributeFrame capturedStorage (captureFrame.trans treeTyped) (sourceDeletionWhole_effect capturedStorage probe).1
  have rejectionFrame := sourceLnfDeletionRejectRun_originalFields probedStorage.core.live callback _ _
    (probeFrame.trans (captureFrame.trans treeTyped))
  have treeBefore := rejectionFrame.trans (probeFrame.trans captureFrame)
  have mode := snapshotDepthMode_attributeFrame (snapshotLevelReads_depthMode reads.levelData) treeBefore
  have restored := sourceDfsRestore_targetData rejectedStorage rejectedSaved rejectedContents
    reads.childKeysUnique reads.childKeysComplete reads.intervalKeysUnique reads.intervalKeysComplete mode restore
  have f4 := sourceDfsRestore_graphFrame rejectedStorage restore
  have finalGraph := graphPayloadFrame_trans beforeGraph (graphPayloadFrame_trans rejection.2 f4)
  have finalStorage := sourceDfsRestore_maintained rejectedStorage restore
  exact ⟨restored.1, restored.2.trans treeBefore, finalGraph,
    ⟨finalStorage.core, graphPayloadFrame_registry storage.successors finalGraph, graphPayloadFrame_registry storage.predecessors finalGraph⟩⟩

end LNF.Reducible.DfsD3
