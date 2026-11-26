module

public import LNF.Reducible.SourceUfDryRunExtend
import LNF.Reducible.SourceDfsRestoreTargetAliases
import LNF.Reducible.SourceUfForestLinks

public section

/-! Complete capture/registration/candidate/DFS/dry-run prefix followed by actual
    forest clear/update and saved-value restore loop. Original coverage is BEFORE
    data. This is the forest/link subphase, not the full source-ordered helper. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfDryRunExtend_restore_forest {before captured registered inserted probed changed : OwnedHeap}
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
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {head : Int} {seeds body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryRunExtendRun ⟨self,targets.tree,targets.intervals⟩ head seeds probed changed result body)
    {restored after : OwnedHeap}
    (complete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    (forestRestore : SourceShallowDictionaryRestoreRun targets.forest saved.forestValues changed restored)
    (linksRestore : SourceUfRestoreValuesRun saved.linksList restored after) :
    after.heap targets.forest = before.heap targets.forest ∧
    (∀ key item, data.forest key = some (.reference item) →
      sourceOfflineDsuParent after.heap item = sourceOfflineDsuParent before.heap item ∧
      sourceOfflineDsuRank after.heap item = sourceOfflineDsuRank before.heap item) := by
  have savedData := sourceUfCaller_registrationDfsDryRun_savedInputs storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs dry
  have linkData := sourceUfInsertionCapture_links reads.forest items capture
  have forest := sourceShallowRestore_data savedData.2.2.1.forest
    (sourceUfInsertionCapture_forestSeparate reads.forest capture) forestRestore
  have list := (sourceShallowRestore_arrayFrame savedData.2.2.2.2.2.1 forestRestore).trans savedData.2.2.2.2.2.1
  have contents : UfSavedLinksContents restored.heap links := by
    intro link member
    exact (sourceShallowRestore_arrayFrame (savedData.2.2.2.2.2.2 link member) forestRestore).trans
      (savedData.2.2.2.2.2.2 link member)
  have result := sourceUfRestoreValues_originalLinks linkData.1 list contents linksRestore
  have finalForest : after.heap targets.forest = restored.heap targets.forest := by
    cases linksRestore with
    | restore iteration loop => exact sourceUfRestoreValuesLoop_dictionaryFrame forest loop
  refine ⟨finalForest.trans (forest.trans reads.forest.symm),?_⟩
  intro key item entry
  have member : key ∈ data.forestOrder := complete key (by rw [entry]; intro h; cases h)
  rw [← linkData.2.2.2.2] at member
  obtain ⟨link,inList,equal⟩ := List.mem_map.mp member
  have lookup := linkData.2.2.2.1 link inList
  have same : link.item = item := by
    have equality : some (Value.reference link.item) = some (Value.reference item) :=
      lookup.symm.trans (by simp [readSubscript,reads.forest,equal,entry])
    exact Value.reference.inj (Option.some.inj equality)
  have old := linkData.1 link inList
  have restoredLink := result link inList
  exact ⟨by simpa only [same] using restoredLink.1.trans old.1.symm,
    by simpa only [same] using restoredLink.2.trans old.2.symm⟩

end LNF.Reducible.DfsD3
