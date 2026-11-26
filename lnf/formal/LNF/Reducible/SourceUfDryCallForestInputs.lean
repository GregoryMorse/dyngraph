module

public import LNF.Reducible.SourceUfDryCallForestReceiver
import LNF.Reducible.SourceDfsRestoreTargetAliases
public import LNF.Reducible.SourceUfForestLinks

public section

/-! Actual caller forest/link inputs and source-selected restoration, after
all six DFS restore phases. Original contents are derived, not assumed AFTER. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfDryCall_restoreDfs_forestInputs {before captured registered inserted probed dryAfter prefixState : OwnedHeap}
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
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter prefixState)
    {childRows intervalRows : List UfSavedRow} {childState interState rowState after : OwnedHeap}
    (childSelection : ∀ row, row ∈ childRows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values)
    (intervalSelection : ∀ row, row ∈ intervalRows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values)
    (childComplete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder)
    (intervalComplete : ∀ key, data.intervalRefs key ≠ none → key ∈ data.intervalOrder)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after) :
    after.heap saved.forestValues = some (.dictionary data.forest data.forestOrder) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links ∧
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    UfInsertionOuterSavedMemory after saved links := by
  have current := sourceUfDryCall_restorePrefix_storage storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun
  have inputs := sourceUfDryCall_restorePrefix_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun
  have prefixMemory := inputs.2.1
  have childMemory := sourceUfDryCall_restoreChild_entryMemory storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun childSelection intervalSelection childRestore
  have history := sourceUfInsertionCapture_history storage capture
  have childOwnersCaptured := sourceUfCapture_childRowOwners storage reads capture childSelection
  have childOwnersPrefix : ∀ row, row ∈ childRows → prefixState.owners row.row = some (.childList row.key) := by
    exact fun row member => current.2.2 _ _ (childOwnersCaptured row member)
  have childTargetCaptured := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have childTargetPrefix : prefixState.owners targets.children = some .childDictionary := by
    exact current.2.2 _ _ childTargetCaptured
  have childFrame := sourceUfOldRowsRestore_entryFrame current.2.1 childOwnersPrefix (by intro key token; simp)
    childTargetPrefix (by intro token; simp) childRestore
  have interFrame := sourceUfInterleave_privateFrame childMemory.1 interleave
  have interRegistry := sourceUfInterleave_treeRegistry childMemory.1 interleave
  have interOwners := sourceUfInterleave_owners interleave
  have intervalOwnersCaptured := sourceUfCapture_intervalRowOwners storage reads capture intervalSelection
  have intervalOwners : ∀ row, row ∈ intervalRows → interState.owners row.row = some (.intervalList row.key) := by
    exact fun row member => by simpa only [interOwners] using childMemory.2.2.1 _ _ (intervalOwnersCaptured row member)
  obtain ⟨clock⟩ := storage.core.clock
  have intervalOwnerBefore : before.owners targets.intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  have reverseOwnerBefore : before.owners targets.reverse = some .reverseDictionary := by
    simpa only [Value.reference.inj clock.reverseReference] using clock.reverseOwned
  have intervalOwnerCaptured := maintainedHistory_oldOwners storage history _ _ intervalOwnerBefore
  have reverseOwnerCaptured := maintainedHistory_oldOwners storage history _ _ reverseOwnerBefore
  have intervalTarget : interState.owners targets.intervals = some .intervalDictionary := by
    simpa only [interOwners] using childMemory.2.2.1 _ _ intervalOwnerCaptured
  have intervalFrame := sourceUfOldRowsRestore_entryFrame interRegistry intervalOwners (by intro key token; simp)
    intervalTarget (by intro token; simp) intervalRestore
  have reverseTarget : rowState.owners targets.reverse = some .reverseDictionary := by
    simpa only [intervalFrame.2.2,interOwners] using childMemory.2.2.1 _ _ reverseOwnerCaptured
  have reverseFrame := sourceShallowRestore_privateFrame reverseTarget (by intro token; simp) reverseRestore
  have frame := privateStorageFrame_trans childFrame.1
    (privateStorageFrame_trans interFrame (privateStorageFrame_trans intervalFrame.1 reverseFrame))
  refine ⟨(frame _ 30 prefixMemory.forest).1.trans inputs.2.2.1.forest,
    (frame _ 90 prefixMemory.linksOwned).1.trans inputs.2.2.2.2.2.1,?_,
    (frame _ 92 prefixMemory.tuple).1.trans inputs.2.2.2.2.1,
    ufInsertionOuterSavedMemory_privateFrame prefixMemory frame⟩
  intro link member
  exact (frame _ 91 (prefixMemory.rows link member)).1.trans (inputs.2.2.2.2.2.2.1 link member)

theorem sourceUfDryCall_restoreDfs_forestEntry {before captured registered inserted probed dryAfter prefixState : OwnedHeap}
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
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    {outer : List Value}
    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple dryAfter outer)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter prefixState)
    {childRows intervalRows : List UfSavedRow} {childState interState rowState after : OwnedHeap}
    (childSelection : ∀ row, row ∈ childRows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values)
    (intervalSelection : ∀ row, row ∈ intervalRows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values)
    (childComplete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder)
    (intervalComplete : ∀ key, data.intervalRefs key ≠ none → key ∈ data.intervalOrder)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after) :
    (after.heap saved.forestValues = some (.dictionary data.forest data.forestOrder) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links ∧
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    UfInsertionOuterSavedMemory after saved links) ∧
    outer[6]? = some (.reference targets.lp) ∧
    outer[7]? = some (.reference saved.forestValues) ∧
    outer[8]? = some (.reference saved.linksList) ∧
    readAttribute after.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
  exact ⟨sourceUfDryCall_restoreDfs_forestInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore,
    sourceUfDryCall_restoreDfs_forestReceiver storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childRestore interleave intervalRestore reverseRestore⟩

theorem sourceUfDryCall_restoreDfs_forestLinks {before captured registered inserted probed dryAfter prefixState : OwnedHeap}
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
    {body : Nat} {result : UfDryRunOutcome}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter result body)
    {outer : List Value}
    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple dryAfter outer)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter prefixState)
    {childRows intervalRows : List UfSavedRow} {childState interState rowState after : OwnedHeap}
    (childSelection : ∀ row, row ∈ childRows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values)
    (intervalSelection : ∀ row, row ∈ intervalRows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values)
    (childComplete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder)
    (intervalComplete : ∀ key, data.intervalRefs key ≠ none → key ∈ data.intervalOrder)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState)
    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after)
    {forestAfter : OwnedHeap}
    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    (forestRun : SourceUfForestRestoreRun self outer after forestAfter) :
    forestAfter.heap targets.forest = before.heap targets.forest ∧
    readAttribute forestAfter.heap (.reference self) "lp" = some (.reference targets.lp) ∧
    (∀ key item, data.forest key = some (.reference item) →
      sourceOfflineDsuParent forestAfter.heap item = sourceOfflineDsuParent before.heap item ∧
      sourceOfflineDsuRank forestAfter.heap item = sourceOfflineDsuRank before.heap item) := by
  have entry := sourceUfDryCall_restoreDfs_forestEntry storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore
  have inputs := entry.1
  have receiver := entry.2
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
