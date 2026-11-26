module

public import LNF.Reducible.SourceUfAddNodeOuterSnapshot
import LNF.Reducible.SourceUfCaptureMakeSet
import LNF.Reducible.SourceUfForestDfsFrames
import LNF.Reducible.SourceDfsRestoreTargetAliases

public section

/-! Actual capture/complete registration protects saved forest/link contents;
    literal clear/update and saved-value loop recover the original forest and
    parent/rank. No desired AFTER frame or saved-input oracle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem capture_graphRegistry {before captured : OwnedHeap}
    {self successors predecessors : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (registry : GraphCellRegistry before predecessors)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured) :
    GraphCellRegistry captured predecessors := by
  have frame := sourceUfInsertionCapture_existingFrame capture
  have history := sourceUfInsertionCapture_history storage capture
  have owners := maintainedHistory_oldOwners storage history
  obtain ⟨entries,order,typed⟩ := registry.typed
  have dictFrame := frame _ _ typed
  refine ⟨owners _ _ registry.owned,⟨entries,order,dictFrame.trans typed⟩,?_⟩
  intro key value read
  have old : readSubscript before.heap (.reference predecessors) (.integer key) = some value := by
    simpa only [readSubscript,dictFrame] using read
  obtain ⟨address,values,reference,owned,setTyped⟩ := registry.cells key value old
  exact ⟨address,values,reference,owners _ _ owned,(frame _ _ setTyped).trans setTyped⟩

theorem sourceUfCapture_addNode_savedForest {before captured registered : OwnedHeap} {self successors predecessors : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {node : Int} {parentRole typeRole selfRole : StorageRole}
    {attrs : String → Option Value} {attrOrder : List String} {data : UfInsertionPayload}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners targets.parents = some parentRole)
    (typeOwned : before.owners targets.types = some typeRole)
    (selfOwned : before.owners self = some selfRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole)
    (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion selfRole)
    (lpTyped : before.heap targets.lp = some (.attributes attrs attrOrder))
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfAddNodeRun self successors predecessors targets.tree targets.children
      targets.intervals targets.reverse targets.parents targets.types targets.lp node captured registered) :
    UfInsertionSavedMemory registered saved ∧
    registered.heap saved.forestValues = some (.dictionary data.forest data.forestOrder) ∧
    registered.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents registered.heap links ∧
    UfCapturedLinksReads before.heap links ∧ UfCapturedForestRefs before.heap targets.forest links ∧
    links.map UfSavedLink.key = data.forestOrder := by
  have history := sourceUfInsertionCapture_history storage capture
  have current := maintainedHistory_projection storage history
  have owners := maintainedHistory_oldOwners storage history
  have frame := sourceUfInsertionCapture_existingFrame capture
  have pred := capture_graphRegistry storage predRegistry capture
  have lpCurrent := (frame _ _ lpTyped).trans lpTyped
  have forestRead := sourceUfInsertionCapture_forestRead lpTyped capture
  have memory := sourceUfInsertionCapture_savedMemory storage capture
  have outer := sourceUfInsertionCapture_outerSavedMemory storage capture
  have payload := sourceUfInsertionCapture_savedValues reads capture
  have linksData := sourceUfInsertionCapture_links reads.forest items capture
  have savedFrame := sourceUfAddNode_payloadFrame current pred
    (owners _ _ parentOwned) (owners _ _ typeOwned) (owners _ _ selfOwned)
    parentExcluded typeExcluded selfExcluded lpCurrent forestRead (owners _ _ forestOwned) registration
  have arrays : ∀ address token values, captured.heap address = some (.array values) →
      captured.owners address = some (.privateStorage token) → token ≠ 72 →
      registered.heap address = captured.heap address := by
    intro address token values typed owned different
    exact sourceUfAddNode_privateArrayFrame current pred
      (owners _ _ parentOwned) (owners _ _ typeOwned) (owners _ _ selfOwned)
      parentExcluded typeExcluded selfExcluded lpCurrent forestRead (owners _ _ forestOwned)
      typed owned different registration
  exact ⟨sourceUfAddNode_savedMemoryFrame current pred
      (owners _ _ parentOwned) (owners _ _ typeOwned) (owners _ _ selfOwned)
      parentExcluded typeExcluded selfExcluded lpCurrent forestRead (owners _ _ forestOwned) memory registration,
    (savedFrame _ _ outer.forest (by simp [SnapshotPayloadRegion])).1.trans payload.forest,
    (arrays _ 90 _ linksData.2.1 outer.linksOwned (by decide)).trans linksData.2.1,
    (fun link member => (arrays _ 91 _ (linksData.2.2.1 link member) (outer.rows link member) (by decide)).trans (linksData.2.2.1 link member)),
    linksData.1,linksData.2.2.2.1,linksData.2.2.2.2⟩

theorem sourceUfCapture_addNode_restore_forest {before captured registered : OwnedHeap} {self successors predecessors : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {node : Int} {parentRole typeRole selfRole : StorageRole}
    {attrs : String → Option Value} {attrOrder : List String} {data : UfInsertionPayload}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners targets.parents = some parentRole)
    (typeOwned : before.owners targets.types = some typeRole)
    (selfOwned : before.owners self = some selfRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole)
    (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion selfRole)
    (lpTyped : before.heap targets.lp = some (.attributes attrs attrOrder))
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfAddNodeRun self successors predecessors targets.tree targets.children
      targets.intervals targets.reverse targets.parents targets.types targets.lp node captured registered)
    {restored after : OwnedHeap}
    (complete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    (forestRestore : SourceShallowDictionaryRestoreRun targets.forest saved.forestValues registered restored)
    (linksRestore : SourceUfRestoreValuesRun saved.linksList restored after) :
    after.heap targets.forest = before.heap targets.forest ∧
    (∀ key item, data.forest key = some (.reference item) →
      sourceOfflineDsuParent after.heap item = sourceOfflineDsuParent before.heap item ∧
      sourceOfflineDsuRank after.heap item = sourceOfflineDsuRank before.heap item) := by
  have savedData := sourceUfCapture_addNode_savedForest storage predRegistry parentOwned typeOwned selfOwned parentExcluded typeExcluded selfExcluded lpTyped forestOwned reads items capture registration
  have separate := sourceUfInsertionCapture_forestSeparate reads.forest capture
  have forest := sourceShallowRestore_data savedData.2.1 separate forestRestore
  have list := (sourceShallowRestore_arrayFrame savedData.2.2.1 forestRestore).trans savedData.2.2.1
  have contents : UfSavedLinksContents restored.heap links := by
    intro link member
    exact (sourceShallowRestore_arrayFrame (savedData.2.2.2.1 link member) forestRestore).trans (savedData.2.2.2.1 link member)
  have result := sourceUfRestoreValues_originalLinks savedData.2.2.2.2.1 list contents linksRestore
  have finalForest : after.heap targets.forest = restored.heap targets.forest := by
    cases linksRestore with
    | restore iteration loop => exact sourceUfRestoreValuesLoop_dictionaryFrame forest loop
  refine ⟨finalForest.trans (forest.trans reads.forest.symm),?_⟩
  intro key item entry
  have member : key ∈ data.forestOrder := complete key (by rw [entry]; intro h; cases h)
  rw [← savedData.2.2.2.2.2.2] at member
  obtain ⟨link,inList,equal⟩ := List.mem_map.mp member
  have lookup := savedData.2.2.2.2.2.1 link inList
  have same : link.item = item := by
    have equality : some (Value.reference link.item) = some (Value.reference item) :=
      lookup.symm.trans (by simp [readSubscript,reads.forest,equal,entry])
    exact Value.reference.inj (Option.some.inj equality)
  have old := savedData.2.2.2.2.1 link inList
  have restoredLink := result link inList
  exact ⟨by simpa only [same] using restoredLink.1.trans old.1.symm,
    by simpa only [same] using restoredLink.2.trans old.2.symm⟩

end LNF.Reducible.DfsD3
