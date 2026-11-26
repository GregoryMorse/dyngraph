import LNF.Reducible.SourceUfForeignForestReceiver

/-! Exact original forest dictionary and UF item parent/rank restoration after
    actual failed-fallback forest/link block. BEFORE key-order completeness is
    explicit; no final-helper or later-loop preservation is asserted. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem sourceUfForeignFallbackReject_restoreDfs_forestLinks {before captured registered inserted probed dryAfter entered failed cleaned after : OwnedHeap} {layout : TreeConstructorLayout}
    {sources allsources stack visited intervals reverse parents types lp forest : Nat}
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
    (lpOwned : before.owners targets.lp = some (.privateStorage 71))
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured registered)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    {body : Nat}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter .foreign body)
    {count cost : Int}
    (_fallbackRead : readAttribute dryAfter.heap (.reference self) "fallback_ops" = some (.integer count))
    (fallbackWrite : ownedTreeAttributeAssign dryAfter self "fallback_ops" (.integer (count + 1)) = some entered)
    (_costRead : readAttribute entered.heap (.reference self) "last_size" = some (.integer cost))
    (fallback : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
      intervals reverse parents types lp forest none entered failed)
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned)
    {outer : List Value}
    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple cleaned outer)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after)
    {childRows intervalRows : List UfSavedRow} {childState interState restored : OwnedHeap}
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows after childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState restored)
    {afterReverse : OwnedHeap}
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse restored afterReverse)
    {forestAfter : OwnedHeap}
    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    (forestRun : SourceUfForestRestoreRun self outer afterReverse forestAfter) :
    forestAfter.heap targets.forest = before.heap targets.forest ∧
    readAttribute forestAfter.heap (.reference self) "lp" = some (.reference targets.lp) ∧
    (∀ key item, data.forest key = some (.reference item) →
      sourceOfflineDsuParent forestAfter.heap item = sourceOfflineDsuParent before.heap item ∧
      sourceOfflineDsuRank forestAfter.heap item = sourceOfflineDsuRank before.heap item) := by
  have inputs := sourceUfForeignFallbackReject_restoreDfs_forestInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun childRestore interleave intervalRestore reverseRestore
  have receiver := sourceUfForeignFallbackReject_restoreDfs_forestReceiver storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry _fallbackRead fallbackWrite _costRead fallback cleanup outerUnpack prefixRun childRestore interleave intervalRestore reverseRestore
  have linkData := sourceUfInsertionCapture_links reads.forest items capture
  have separate := sourceUfInsertionCapture_forestSeparate reads.forest capture
  cases forestRun with
  | @restore lp forest source list bound restored forestAfter lpLocal forestLocal linksLocal lpWrite forestField forestRestore linksRestore =>
    have lpSame : lp = targets.lp := Value.reference.inj (Option.some.inj (lpLocal.symm.trans receiver.1))
    have sourceSame : source = saved.forestValues := Value.reference.inj (Option.some.inj (forestLocal.symm.trans receiver.2.1))
    have listSame : list = saved.linksList := Value.reference.inj (Option.some.inj (linksLocal.symm.trans receiver.2.2.1))
    subst lp source list
    have boundField := (ufAttributeAssign_namedFieldFrame (address := targets.lp) (by decide : "djs_forest" ≠ "lp") lpWrite).trans receiver.2.2.2
    have actualField := sourceUfForest_readField forestField
    have forestSame : forest = targets.forest := Value.reference.inj (Option.some.inj (actualField.symm.trans boundField))
    subst forest
    have savedForest := (ufAttributeAssign_dictionaryFrame inputs.1 lpWrite).trans inputs.1
    have restoredForest := sourceShallowRestore_data savedForest separate forestRestore
    have listBound := (ufAttributeAssign_arrayFrame inputs.2.1 lpWrite).trans inputs.2.1
    have listRestored := (sourceShallowRestore_arrayFrame listBound forestRestore).trans listBound
    have rowsRestored : UfSavedLinksContents restored.heap links := by
      intro link member
      have typed := inputs.2.2.1 link member
      have boundTyped := (ufAttributeAssign_arrayFrame typed lpWrite).trans typed
      exact (sourceShallowRestore_arrayFrame boundTyped forestRestore).trans boundTyped
    have restoredLinks := sourceUfRestoreValues_originalLinks linkData.1 listRestored rowsRestored linksRestore
    have lpRead : readAttribute bound.heap (.reference self) "lp" = some (.reference targets.lp) := by
      rw [ufAttributeAssign_read lpWrite "lp"]
      simp only [ite_true]
    obtain ⟨selfEntries,selfOrder,selfTyped⟩ := ufReadAttribute_beforeType lpRead
    have selfFrame := sourceShallowRestore_attributeFrame selfTyped forestRestore
    have lpAtRestored : readAttribute restored.heap (.reference self) "lp" = some (.reference targets.lp) := by
      simpa only [readAttribute,selfFrame] using lpRead
    have dictionaryFrame : forestAfter.heap targets.forest = restored.heap targets.forest := by
      cases linksRestore with
      | restore iteration loop => exact sourceUfRestoreValuesLoop_dictionaryFrame restoredForest loop
    have lpFinal : readAttribute forestAfter.heap (.reference self) "lp" = some (.reference targets.lp) := by
      cases linksRestore with
      | restore iteration loop =>
        exact (sourceUfRestoreValuesLoop_namedFieldFrame (by decide) (by decide) loop).trans lpAtRestored
    refine ⟨dictionaryFrame.trans (restoredForest.trans reads.forest.symm),lpFinal,?_⟩
    intro key item entry
    have inOrder : key ∈ data.forestOrder := forestComplete key (by rw [entry]; intro h; cases h)
    rw [← linkData.2.2.2.2] at inOrder
    obtain ⟨link,member,keyEqual⟩ := List.mem_map.mp inOrder
    have lookup := linkData.2.2.2.1 link member
    have itemSame : link.item = item := by
      have same : some (Value.reference link.item) = some (Value.reference item) :=
        lookup.symm.trans (by simp [readSubscript,reads.forest,keyEqual,entry])
      exact Value.reference.inj (Option.some.inj same)
    have old := linkData.1 link member
    have final := restoredLinks link member
    exact ⟨by simpa only [itemSame] using final.1.trans old.1.symm,
      by simpa only [itemSame] using final.2.trans old.2.symm⟩


end LNF.Reducible.DfsD3
