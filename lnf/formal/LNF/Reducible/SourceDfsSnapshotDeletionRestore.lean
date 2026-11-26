module

public import LNF.Reducible.SourceDfsSnapshotDeletionWhole
import LNF.Reducible.SourceDfsRestoreTargetData
import LNF.Reducible.SourceDfsRestoreTargetFrames

public section

/-! Actual capture supplies the ordinary succ pointer required by deletion's
    child registry. Full deletion supplies its own saved PAYLOAD frame; restore
    derives original six-field data. Caller graph/rejection binding stays open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceDfsSnapshot_childField {before after : OwnedHeap} {tree children intervals reverse tuple : Nat} {snapshot : DfsRestoreInputs}
    (run : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple after) :
    readAttribute before.heap (.reference tree) "succ" = some (.reference children) := by
  cases run with
  | snapshot childField child parentField parent rootField roots level clock rev returnTuple => exact childField

theorem sourceCaptureDeletionRestore_originalData {before captured probed after : OwnedHeap}
    {tree children intervals reverse graph pred tuple childTemporary intervalTemporary : Nat} {source target : Int}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (capture : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple captured)
    (probe : SourceDeletionWholeRun tree children intervals reverse graph pred source target captured probed)
    (restore : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary probed after) :
    DfsSnapshotReads after.heap tree children intervals reverse data ∧ after.heap tree = before.heap tree := by
  have captureHistory := sourceDfsSnapshot_history storage capture
  have captureStorage := sourceDfsSnapshot_maintained storage capture
  have childField := sourcePrimitiveHistory_succField storage (sourceDfsSnapshot_childField capture) captureHistory
  have saved := sourceDfsSnapshot_savedMemory storage capture
  have contents := sourceDfsSnapshot_contents reads capture
  have preserved := sourceDeletionWhole_snapshotContents captureStorage childField saved contents probe
  have effect := sourceDeletionWhole_effect captureStorage probe
  have current := deletionEffect_storage captureStorage effect
  obtain ⟨treeEntries, treeOrder, treeTyped⟩ := reads.treeTyped
  have captureFrame := sourceDfsSnapshot_existingFrame capture _ _ treeTyped
  have probeFrame := sourceMaintainedHistory_attributeFrame captureStorage (captureFrame.trans treeTyped) effect.1
  have mode := snapshotDepthMode_attributeFrame (snapshotLevelReads_depthMode reads.levelData) (probeFrame.trans captureFrame)
  have restored := sourceDfsRestore_targetData current preserved.2 preserved.1
    reads.childKeysUnique reads.childKeysComplete reads.intervalKeysUnique reads.intervalKeysComplete mode restore
  exact ⟨restored.1, restored.2.trans (probeFrame.trans captureFrame)⟩

end LNF.Reducible.DfsD3
