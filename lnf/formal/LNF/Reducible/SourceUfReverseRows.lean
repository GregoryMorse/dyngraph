module

public import LNF.Reducible.SourceUfTwoRows

public section

/-! Actual reverse clear/update extends the complete two-row restoration.
    Saved input protection, target typing and receiver separation are derived
    through actual operations; pred/root/level output observations remain open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfInterleave_treeRegistry {before after : OwnedHeap} {tree : Nat} {snapshot : DfsRestoreInputs}
    (registry : TreeFieldRegistry before tree) (run : SourceUfDfsInterleaveRun tree snapshot before after) :
    TreeFieldRegistry after tree := by
  obtain ⟨entries,order,typed⟩ := registry.attributes
  cases run with
  | @restore parent root parentRestored after sliced parentField pred rootField roots level =>
    have first := sourceShallowRestore_attributeFrame typed pred
    have second := arrayMutation_attributes _ _ (arraySliceAssign_mutation roots) _ _ _ (first.trans typed)
    have third := sourceOptionalLevelRestore_attributeFrame (second.trans (first.trans typed)) level
    have predOwners := sourceUfShallowRestore_owners pred
    have levelOwners := sourceUfOptionalLevel_owners level
    have owners := levelOwners.trans predOwners
    have current := treeFieldRegistry_heapFrame registry (third.trans (second.trans first))
    have stateEqual : (⟨after.heap,before.owners⟩ : OwnedHeap) = after := by
      cases after
      simp_all only
    exact stateEqual ▸ current

theorem sourceUfInsertionRestore_twoRows_reverse
    {before captured probe prefixState childState interState rowState after : OwnedHeap}
    {self graph : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {data : UfInsertionPayload} {childRows intervalRows : List UfSavedRow}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (reads : UfInsertionPayloadReads before.heap targets data)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe prefixState)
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
    after.heap targets.reverse = before.heap targets.reverse ∧
    after.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → after.heap address = before.heap address) ∧
    after.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → after.heap address = before.heap address) := by
  have rowsResult := sourceUfInsertionRestore_twoRows storage reads capture operations prefixRun childSelection intervalSelection
    childComplete intervalComplete childRestore interleave intervalRestore
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have entry := sourceUfCapture_operations_prefix_entryMemory storage capture operations prefixRun
  have childMemory := sourceUfCapture_prefix_restoreChild_entryMemory storage reads capture operations prefixRun
    childSelection intervalSelection childRestore
  have history := sourceUfInsertionCapture_history storage capture
  have childOwnersCaptured := sourceUfCapture_childRowOwners storage reads capture childSelection
  have childOwnersPrefix : ∀ row, row ∈ childRows → prefixState.owners row.row = some (.childList row.key) := by
    simpa only [entry.2.2] using childOwnersCaptured
  have childTargetCaptured := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have childTargetPrefix : prefixState.owners targets.children = some .childDictionary := by
    simpa only [entry.2.2] using childTargetCaptured
  have childFrame := sourceUfOldRowsRestore_entryFrame entry.1 childOwnersPrefix (by intro key token; simp)
    childTargetPrefix (by intro token; simp) childRestore
  have interFrame := sourceUfInterleave_privateFrame childMemory.1 interleave
  have interRegistry := sourceUfInterleave_treeRegistry childMemory.1 interleave
  have interOwners := sourceUfInterleave_owners interleave
  have interMemory := snapshotSavedMemory_privateFrame childMemory.2.1.dfs interFrame
  have intervalOwnersCaptured := sourceUfCapture_intervalRowOwners storage reads capture intervalSelection
  have intervalOwners : ∀ row, row ∈ intervalRows → interState.owners row.row = some (.intervalList row.key) := by
    simpa only [interOwners,childMemory.2.2.1] using intervalOwnersCaptured
  obtain ⟨clock⟩ := storage.core.clock
  have intervalOwnerBefore : before.owners targets.intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  have reverseOwnerBefore : before.owners targets.reverse = some .reverseDictionary := by
    simpa only [Value.reference.inj clock.reverseReference] using clock.reverseOwned
  have intervalOwnerCaptured := maintainedHistory_oldOwners storage history _ _ intervalOwnerBefore
  have reverseOwnerCaptured := maintainedHistory_oldOwners storage history _ _ reverseOwnerBefore
  have intervalTarget : interState.owners targets.intervals = some .intervalDictionary := by
    simpa only [interOwners,childMemory.2.2.1] using intervalOwnerCaptured
  have intervalFrame := sourceUfOldRowsRestore_entryFrame interRegistry intervalOwners (by intro key token; simp)
    intervalTarget (by intro token; simp) intervalRestore
  have rowOwners : rowState.owners = captured.owners := intervalFrame.2.2.trans (interOwners.trans childMemory.2.2.1)
  have reverseTarget : rowState.owners targets.reverse = some .reverseDictionary := by
    simpa only [rowOwners] using reverseOwnerCaptured
  have reverseSourceOwner := (intervalFrame.1 _ _ interMemory.reverseOwned).2.trans interMemory.reverseOwned
  have reverseProtectedProbe := sourceUfOperations_dictionaryFrame contents.dfs.reverse operations
  have reverseProtectedPrefix := sourceUfRestorePrefix_dictionaryFrame (reverseProtectedProbe.trans contents.dfs.reverse) prefixRun
  have reverseProtectedChild := (childFrame.1 _ _ entry.2.1.dfs.reverseOwned).1
  have reverseProtectedInter := (interFrame _ _ childMemory.2.1.dfs.reverseOwned).1
  have reverseProtectedRows := (intervalFrame.1 _ _ interMemory.reverseOwned).1
  have savedReverse : rowState.heap saved.dfs.reverse = some (.dictionary data.dfs.reverse data.dfs.reverseOrder) :=
    reverseProtectedRows.trans (reverseProtectedInter.trans (reverseProtectedChild.trans
      (reverseProtectedPrefix.trans (reverseProtectedProbe.trans contents.dfs.reverse))))
  have capturedReverse := (sourceUfInsertionCapture_existingFrame capture _ _ reads.dfs.reverseData).trans reads.dfs.reverseData
  have probeReverse := (sourceUfOperations_dictionaryFrame capturedReverse operations).trans capturedReverse
  have prefixReverse := (sourceUfRestorePrefix_dictionaryFrame probeReverse prefixRun).trans probeReverse
  obtain ⟨childEntries,childOrder,childReverse⟩ := sourceUfOldRowsRestore_dictionaryType prefixReverse childRestore
  have reverseOwnerChild : childState.owners targets.reverse = some .reverseDictionary := by
    simpa only [childMemory.2.2.1] using reverseOwnerCaptured
  have interReverse := (sourceUfInterleave_foreignFrame childMemory.1 reverseOwnerChild
    (by simp) (by simp) (by simp) interleave).trans childReverse
  obtain ⟨rowEntries,rowOrder,rowReverse⟩ := sourceUfOldRowsRestore_dictionaryType interReverse intervalRestore
  have different := snapshotReceiver_separate reverseSourceOwner reverseTarget (by intro token; simp)
  have reverseResult := sourceUfShallowRestore_contents rowReverse savedReverse different reverseRestore
  have foreign := sourceUfShallowRestore_roleFrame reverseTarget reverseRestore
  have childOwner : rowState.owners targets.children = some .childDictionary := by
    simpa only [rowOwners] using childTargetCaptured
  have intervalOwner : rowState.owners targets.intervals = some .intervalDictionary := by
    simpa only [rowOwners] using intervalOwnerCaptured
  refine ⟨reverseResult.trans reads.dfs.reverseData.symm,
    (foreign _ _ childOwner (by simp)).trans rowsResult.1,?_,
    (foreign _ _ intervalOwner (by simp)).trans rowsResult.2.2.1,?_⟩
  · intro key address ref
    have oldRead : readSubscript before.heap (.reference targets.children) (.integer key) = some (.reference address) := by
      simpa only [readSubscript,reads.children] using ref
    obtain ⟨cell,values,reference,owned,array⟩ := storage.core.children.cells _ _ oldRead
    have equal := Value.reference.inj reference
    subst cell
    have capturedOwner := maintainedHistory_oldOwners storage history _ _ owned
    have currentOwner : rowState.owners address = some (.childList key) := by
      simpa only [rowOwners] using capturedOwner
    exact (foreign _ _ currentOwner (by simp)).trans (rowsResult.2.1 key address ref)
  · intro key address ref
    have oldRead : readSubscript before.heap (.reference targets.intervals) (.integer key) = some (.reference address) := by
      simpa only [readSubscript,reads.intervals] using ref
    obtain ⟨cell,reference,owned⟩ := clock.cellsOwned _ _ oldRead
    have equal := Value.reference.inj reference
    subst cell
    have capturedOwner := maintainedHistory_oldOwners storage history _ _ owned
    have currentOwner : rowState.owners address = some (.intervalList key) := by
      simpa only [rowOwners] using capturedOwner
    exact (foreign _ _ currentOwner (by simp)).trans (rowsResult.2.2.2 key address ref)

end LNF.Reducible.DfsD3
