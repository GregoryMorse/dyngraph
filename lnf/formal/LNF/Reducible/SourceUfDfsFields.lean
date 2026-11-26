module

public import LNF.Reducible.SourceUfAuxiliaryRestore

public section

/-! The literal DFS restore prefix through reverse.update: all old child and
    interval references/arrays, ordered reverse contents, pred/root and enabled
    level payloads are recovered. Full UF/helper/caller scope remains separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfAuxiliary_tailFrame {before middle after : OwnedHeap}
    {tree intervals reverse oldRows savedRows reverseSource : Nat} {rows : List UfSavedRow}
    {data : DfsSnapshotPayload} (registry : TreeFieldRegistry before tree)
    (contents : UfDfsAuxiliaryRestored before.heap tree data)
    (rowOwners : ∀ row, row ∈ rows → before.owners row.row = some (.intervalList row.key))
    (intervalOwner : before.owners intervals = some .intervalDictionary)
    (reverseOwner : before.owners reverse = some .reverseDictionary)
    (intervalRestore : SourceUfOldRowsRestoreRun intervals oldRows savedRows rows before middle)
    (reverseRestore : SourceShallowDictionaryRestoreRun reverse reverseSource middle after) :
    UfDfsAuxiliaryRestored after.heap tree data := by
  have entryFrame := sourceUfOldRowsRestore_entryFrame registry rowOwners (by intro key token; simp)
    intervalOwner (by intro token; simp) intervalRestore
  have currentReverse : middle.owners reverse = some .reverseDictionary := by
    simpa only [entryFrame.2.2] using reverseOwner
  have frame : ∀ address role, before.owners address = some role →
      (∀ key, role ≠ .intervalList key) → role ≠ .intervalDictionary → role ≠ .reverseDictionary →
      after.heap address = before.heap address := by
    intro address role owned nonRows nonInterval nonReverse
    have first := sourceUfOldRowsRestore_foreignFrame owned rowOwners nonRows intervalOwner nonInterval intervalRestore
    have current : middle.owners address = some role := by simpa only [entryFrame.2.2] using owned
    have second := sourceUfShallowRestore_roleFrame currentReverse reverseRestore address role current nonReverse
    exact second.trans first
  have treeFrame := frame tree .treeAttributes registry.owned (by intro key; simp) (by decide) (by decide)
  obtain ⟨parent,parentField,parentTyped⟩ := contents.parents
  obtain ⟨root,rootField,rootTyped⟩ := contents.roots
  have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) registry (by decide) parentField
  have rootOwner := treeFieldRegistry_readOwner (role := .rootChildren) registry (by decide) rootField
  refine ⟨⟨parent,by simpa only [readAttribute,treeFrame] using parentField,
      (frame parent .parentDictionary parentOwner (by intro key; simp) (by decide) (by decide)).trans parentTyped⟩,
    ⟨root,by simpa only [readAttribute,treeFrame] using rootField,
      (frame root .rootChildren rootOwner (by intro key; simp) (by decide) (by decide)).trans rootTyped⟩,?_⟩
  intro values keys present
  obtain ⟨level,field,typed⟩ := contents.level values keys present
  have owned := treeFieldRegistry_readOwner (role := .levelDictionary) registry (by decide) field
  exact ⟨level,by simpa only [readAttribute,treeFrame] using field,
    (frame level .levelDictionary owned (by intro key; simp) (by decide) (by decide)).trans typed⟩

theorem sourceUfInsertionRestore_dfsFields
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
    UfDfsAuxiliaryRestored after.heap targets.tree data.dfs ∧
    after.heap targets.reverse = before.heap targets.reverse ∧
    after.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → after.heap address = before.heap address) ∧
    after.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → after.heap address = before.heap address) := by
  have allRows := sourceUfInsertionRestore_twoRows_reverse storage reads capture operations prefixRun
    childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore
  have auxiliary := sourceUfInsertionRestore_interleaveAuxiliary storage reads capture operations prefixRun
    childSelection childRestore intervalSelection interleave
  have childMemory := sourceUfCapture_prefix_restoreChild_entryMemory storage reads capture operations prefixRun
    childSelection intervalSelection childRestore
  have interRegistry := sourceUfInterleave_treeRegistry childMemory.1 interleave
  have interOwners := sourceUfInterleave_owners interleave
  have capturedRowOwners := sourceUfCapture_intervalRowOwners storage reads capture intervalSelection
  have rowOwners : ∀ row, row ∈ intervalRows → interState.owners row.row = some (.intervalList row.key) := by
    simpa only [interOwners,childMemory.2.2.1] using capturedRowOwners
  obtain ⟨clock⟩ := storage.core.clock
  have intervalOwnerBefore : before.owners targets.intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  have reverseOwnerBefore : before.owners targets.reverse = some .reverseDictionary := by
    simpa only [Value.reference.inj clock.reverseReference] using clock.reverseOwned
  have history := sourceUfInsertionCapture_history storage capture
  have intervalCaptured := maintainedHistory_oldOwners storage history _ _ intervalOwnerBefore
  have reverseCaptured := maintainedHistory_oldOwners storage history _ _ reverseOwnerBefore
  have intervalOwner : interState.owners targets.intervals = some .intervalDictionary := by
    simpa only [interOwners,childMemory.2.2.1] using intervalCaptured
  have reverseOwner : interState.owners targets.reverse = some .reverseDictionary := by
    simpa only [interOwners,childMemory.2.2.1] using reverseCaptured
  exact ⟨sourceUfAuxiliary_tailFrame interRegistry auxiliary rowOwners intervalOwner reverseOwner intervalRestore reverseRestore,
    allRows⟩

end LNF.Reducible.DfsD3
