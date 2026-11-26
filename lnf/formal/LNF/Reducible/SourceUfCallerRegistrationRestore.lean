module

public import LNF.Reducible.SourceUfCallerRegistration
import LNF.Reducible.SourceUfAddNodeOperationsRestore
import LNF.Reducible.SourceDfsRestoreTargetAliases
import LNF.Reducible.SourceUfForestLinks

public section

/-! Selected complete registration followed by actual UF operations. Saved native
    payload and forest/link restore inputs are derived from original capture;
    this is not yet the DFS/sweep/full-helper rejection theorem. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem dictionaryLists_operations {before after : OwnedHeap} {address : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists before.heap address data order)
    (run : SourceUfOperationsRun before after) : SnapshotDictionaryLists after.heap address data order := by
  apply snapshotDictionaryLists_ofRaw
    ((sourceUfOperations_dictionaryFrame view.typed run).trans view.typed) view.absent
  intro key value read
  obtain ⟨cell,values,reference,typed,actual⟩ := view.cells key value read
  exact ⟨cell,values,reference,(sourceUfOperations_arrayFrame typed run).trans typed,actual⟩

theorem sourceUfOperations_payloadContents {before after : OwnedHeap} {saved : UfInsertionSaved} {data : UfInsertionPayload}
    (contents : UfInsertionPayloadContents before.heap saved data)
    (run : SourceUfOperationsRun before after) : UfInsertionPayloadContents after.heap saved data := by
  have level : SnapshotLevelContents after.heap saved.dfs.level data.dfs.level := by
    cases typed : data.dfs.level with
    | none => simpa only [SnapshotLevelContents,typed] using contents.dfs.level
    | some value =>
      obtain ⟨address,reference,heap⟩ := (show ∃ address, saved.dfs.level = .reference address ∧
        before.heap address = some (.dictionary value.1 value.2) from by
          simpa only [SnapshotLevelContents,typed] using contents.dfs.level)
      exact ⟨address,reference,(sourceUfOperations_dictionaryFrame heap run).trans heap⟩
  exact ⟨⟨dictionaryLists_operations contents.dfs.children run,
      (sourceUfOperations_dictionaryFrame contents.dfs.parents run).trans contents.dfs.parents,
      (sourceUfOperations_arrayFrame contents.dfs.roots run).trans contents.dfs.roots,
      level,dictionaryLists_operations contents.dfs.intervals run,
      (sourceUfOperations_dictionaryFrame contents.dfs.reverse run).trans contents.dfs.reverse⟩,
    (sourceUfOperations_arrayFrame contents.dfsTuple run).trans contents.dfsTuple,
    (sourceUfOperations_dictionaryFrame contents.children run).trans contents.children,
    (sourceUfOperations_dictionaryFrame contents.intervals run).trans contents.intervals,
    (sourceUfOperations_dictionaryFrame contents.forest run).trans contents.forest,
    (sourceUfOperations_dictionaryFrame contents.parents run).trans contents.parents,
    (sourceUfOperations_dictionaryFrame contents.types run).trans contents.types,
    (sourceUfOperations_arrayFrame contents.counts run).trans contents.counts⟩

theorem sourceUfCaller_registrationOperations_savedForest {before captured registered : OwnedHeap}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {data : UfInsertionPayload} {x y : Int}
    {parentRole typeRole : StorageRole} {attrs : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners targets.parents = some parentRole)
    (typeOwned : before.owners targets.types = some typeRole)
    (selfOwned : before.owners self = some (.privateStorage token))
    (parentAllowed : MaintainedAuxiliaryRole parentRole) (typeAllowed : MaintainedAuxiliaryRole typeRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole) (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (lpTyped : before.heap targets.lp = some (.attributes attrs order)) (different : targets.lp ≠ self)
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    {changed restored after : OwnedHeap}
    (operations : SourceUfOperationsRun registered changed)
    (complete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    (forestRestore : SourceShallowDictionaryRestoreRun targets.forest saved.forestValues changed restored)
    (linksRestore : SourceUfRestoreValuesRun saved.linksList restored after) :
    after.heap targets.forest = before.heap targets.forest ∧
    (∀ key item, data.forest key = some (.reference item) →
      sourceOfflineDsuParent after.heap item = sourceOfflineDsuParent before.heap item ∧
      sourceOfflineDsuRank after.heap item = sourceOfflineDsuRank before.heap item) := by
  have result := sourceUfCaller_registrationProbeSavedMemory storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration
  have linkData := sourceUfInsertionCapture_links reads.forest items capture
  have savedData : registered.heap saved.forestValues = some (.dictionary data.forest data.forestOrder) ∧
      registered.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
      UfSavedLinksContents registered.heap links ∧ UfCapturedLinksReads before.heap links ∧
      UfCapturedForestRefs before.heap targets.forest links ∧ links.map UfSavedLink.key = data.forestOrder :=
    ⟨result.2.1.forest,result.2.2.2.1,result.2.2.2.2.1,linkData.1,linkData.2.2.2.1,linkData.2.2.2.2⟩
  have currentForest := (sourceUfOperations_dictionaryFrame savedData.1 operations).trans savedData.1
  have currentList := (sourceUfOperations_arrayFrame savedData.2.1 operations).trans savedData.2.1
  have currentRows : UfSavedLinksContents changed.heap links := by
    intro link member
    exact (sourceUfOperations_arrayFrame (savedData.2.2.1 link member) operations).trans (savedData.2.2.1 link member)
  have separate := sourceUfInsertionCapture_forestSeparate reads.forest capture
  have forest := sourceShallowRestore_data currentForest separate forestRestore
  have list := (sourceShallowRestore_arrayFrame currentList forestRestore).trans currentList
  have contents : UfSavedLinksContents restored.heap links := by
    intro link member
    exact (sourceShallowRestore_arrayFrame (currentRows link member) forestRestore).trans (currentRows link member)
  have result := sourceUfRestoreValues_originalLinks savedData.2.2.2.1 list contents linksRestore
  have finalForest : after.heap targets.forest = restored.heap targets.forest := by
    cases linksRestore with
    | restore iteration loop => exact sourceUfRestoreValuesLoop_dictionaryFrame forest loop
  refine ⟨finalForest.trans (forest.trans reads.forest.symm),?_⟩
  intro key item entry
  have member : key ∈ data.forestOrder := complete key (by rw [entry]; intro h; cases h)
  rw [← savedData.2.2.2.2.2] at member
  obtain ⟨link,inList,equal⟩ := List.mem_map.mp member
  have lookup := savedData.2.2.2.2.1 link inList
  have same : link.item = item := by
    have equality : some (Value.reference link.item) = some (Value.reference item) :=
      lookup.symm.trans (by simp [readSubscript,reads.forest,equal,entry])
    exact Value.reference.inj (Option.some.inj equality)
  have old := savedData.2.2.2.1 link inList
  have restoredLink := result link inList
  exact ⟨by simpa only [same] using restoredLink.1.trans old.1.symm,
    by simpa only [same] using restoredLink.2.trans old.2.symm⟩

end LNF.Reducible.DfsD3
