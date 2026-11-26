module

public import LNF.Reducible.SourceUfCaptureAddNodeRestore
import LNF.Reducible.SourceDfsRestoreTargetAliases
import LNF.Reducible.SourceUfForestLinks

public section

/-! Non-readonly UF operations after complete registration preserve the captured
    restore inputs. Exact old forest/order and parent/rank follow from actual
    clear/update and saved-value loop; no AFTER snapshot certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfCapture_addNode_operations_restore_forest {before captured registered : OwnedHeap} {self successors predecessors : Nat}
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
    {changed restored after : OwnedHeap}
    (operations : SourceUfOperationsRun registered changed)
    (complete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    (forestRestore : SourceShallowDictionaryRestoreRun targets.forest saved.forestValues changed restored)
    (linksRestore : SourceUfRestoreValuesRun saved.linksList restored after) :
    after.heap targets.forest = before.heap targets.forest ∧
    (∀ key item, data.forest key = some (.reference item) →
      sourceOfflineDsuParent after.heap item = sourceOfflineDsuParent before.heap item ∧
      sourceOfflineDsuRank after.heap item = sourceOfflineDsuRank before.heap item) := by
  have savedData := sourceUfCapture_addNode_savedForest storage predRegistry parentOwned typeOwned selfOwned
    parentExcluded typeExcluded selfExcluded lpTyped forestOwned reads items capture registration
  have currentForest := (sourceUfOperations_dictionaryFrame savedData.2.1 operations).trans savedData.2.1
  have currentList := (sourceUfOperations_arrayFrame savedData.2.2.1 operations).trans savedData.2.2.1
  have currentRows : UfSavedLinksContents changed.heap links := by
    intro link member
    exact (sourceUfOperations_arrayFrame (savedData.2.2.2.1 link member) operations).trans (savedData.2.2.2.1 link member)
  have separate := sourceUfInsertionCapture_forestSeparate reads.forest capture
  have forest := sourceShallowRestore_data currentForest separate forestRestore
  have list := (sourceShallowRestore_arrayFrame currentList forestRestore).trans currentList
  have contents : UfSavedLinksContents restored.heap links := by
    intro link member
    exact (sourceShallowRestore_arrayFrame (currentRows link member) forestRestore).trans (currentRows link member)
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
