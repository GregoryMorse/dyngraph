module

import LNF.Reducible.SourceDfsRestoreRowDomains
public import LNF.Reducible.SourceDfsRegistrationDomains
import LNF.Reducible.SourceUfDfsRegistrationMemory

public section

/-! Actual capture, chronological default registrations, then six-part restore.
Saved source contents and depth mode are derived through the produced heaps.
This finite composition does not bind an entire caller or graph vertex domain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem registration_protection {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {vertices final : List Int}
    {entries : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap tree = some (.attributes entries order))
    (history : SourceDfsRegistrationHistory tree children intervals reverse before vertices after final) :
    MaintainedBackendStorage after tree children intervals reverse graph ∧
    PrivateStorageFrame before after ∧ after.heap tree = before.heap tree := by
  induction history with
  | done => exact ⟨storage, fun _ _ _ => ⟨rfl, rfl⟩, rfl⟩
  | add call tail ih =>
    have frame := sourceAddNodeDfs_attributeFrame storage typed call
    obtain ⟨last, privateTail, treeTail⟩ := ih (sourceAddNodeDfs_maintained storage call) (frame.trans typed)
    exact ⟨last, privateStorageFrame_trans (sourceAddNodeDfs_privateFrame storage call) privateTail,
      treeTail.trans frame⟩

theorem sourceDfsSnapshot_registrationRestore_rowDomain {before captured probed after : OwnedHeap}
    {tree children intervals reverse graph tuple childTemporary intervalTemporary : Nat}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload} {vertices final : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (capture : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple captured)
    (registrations : SourceDfsRegistrationHistory tree children intervals reverse captured vertices probed final)
    (restore : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary probed after) :
    DfsSnapshotReads after.heap tree children intervals reverse data ∧
    (∀ key : Int,
      (readSubscript after.heap (.reference children) (.integer key) ≠ none ↔ data.children key ≠ none) ∧
      (readSubscript after.heap (.reference intervals) (.integer key) ≠ none ↔ data.intervals key ≠ none)) ∧
    (∀ key, data.children key ≠ none → ∃ cell values,
      readSubscript after.heap (.reference children) (.integer key) = some (.reference cell) ∧
      after.heap cell = some (.array values) ∧ data.children key = some values) ∧
    (∀ key, data.intervals key ≠ none → ∃ cell values,
      readSubscript after.heap (.reference intervals) (.integer key) = some (.reference cell) ∧
      after.heap cell = some (.array values) ∧ data.intervals key = some values) := by
  obtain ⟨entries, order, typed⟩ := reads.treeTyped
  have captureFrame := sourceDfsSnapshot_existingFrame capture
  have capturedTyped := (captureFrame _ _ typed).trans typed
  have capturedStorage := sourceDfsSnapshot_maintained storage capture
  have saved := sourceDfsSnapshot_savedMemory storage capture
  have contents := sourceDfsSnapshot_contents reads capture
  obtain ⟨probedStorage, privateFrame, treeFrame⟩ :=
    registration_protection capturedStorage capturedTyped registrations
  have protectedSaved := snapshotSavedMemory_privateFrame saved privateFrame
  have protectedContents := snapshotContents_privateFrame saved contents privateFrame
  have mode := snapshotDepthMode_attributeFrame (snapshotLevelReads_depthMode reads.levelData)
    (treeFrame.trans (captureFrame _ _ typed))
  have restoredReads := (sourceDfsRestore_targetData probedStorage protectedSaved protectedContents
    reads.childKeysUnique reads.childKeysComplete reads.intervalKeysUnique reads.intervalKeysComplete mode restore).1
  have domain := sourceDfsRestore_rowKeyDomain probedStorage protectedSaved protectedContents
    reads.childKeysUnique reads.childKeysComplete reads.intervalKeysUnique reads.intervalKeysComplete mode restore
  have references := sourceDfsRestore_rowReferences probedStorage protectedSaved protectedContents
    reads.childKeysUnique reads.childKeysComplete reads.intervalKeysUnique reads.intervalKeysComplete mode restore
  exact ⟨restoredReads, domain, references⟩

end LNF.Reducible.DfsD3
