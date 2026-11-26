module

public import LNF.Reducible.SourceUfReverseRows
import LNF.Reducible.SourceDfsSnapshotRestoreData
import LNF.Reducible.SourceDfsRestoreTargetAliases

public section

/-! Captured auxiliary DFS contents feed the literal pred/root/optional-level
    interleave. Receiver roles and separation come from current registries;
    no output equality or unchanged after-state is an input. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure UfDfsAuxiliaryContents (heap : Heap) (saved : DfsRestoreInputs) (data : DfsSnapshotPayload) : Prop where
  parents : heap saved.parents = some (.dictionary data.parents data.parentOrder)
  roots : heap saved.roots = some (.array data.roots)
  level : SnapshotLevelContents heap saved.level data.level

structure UfDfsAuxiliaryRestored (heap : Heap) (tree : Nat) (data : DfsSnapshotPayload) : Prop where
  parents : ∃ address, readAttribute heap (.reference tree) "pred" = some (.reference address) ∧
    heap address = some (.dictionary data.parents data.parentOrder)
  roots : ∃ address, readAttribute heap (.reference tree) "root_succ" = some (.reference address) ∧
    heap address = some (.array data.roots)
  level : ∀ entries order, data.level = some (entries,order) →
    ∃ address, readAttribute heap (.reference tree) "level" = some (.reference address) ∧
      heap address = some (.dictionary entries order)

theorem sourceUfOptionalLevel_contents {before after : OwnedHeap} {tree : Nat} {source : Value}
    {payload : Option ((Int → Option Value) × List Int)}
    (registry : TreeFieldRegistry before tree) (owned : SnapshotLevelOwned before.owners source)
    (contents : SnapshotLevelContents before.heap source payload)
    (run : SourceOptionalLevelRestoreRun tree source before after) :
    ∀ entries order, payload = some (entries,order) →
      ∃ address, readAttribute after.heap (.reference tree) "level" = some (.reference address) ∧
        after.heap address = some (.dictionary entries order) := by
  intro values keys same
  rw [same] at contents
  obtain ⟨saved,reference,typed⟩ := contents
  rw [reference] at run owned
  cases run with
  | enabled field restore =>
    have targetOwner := treeFieldRegistry_readOwner (role := .levelDictionary) registry (by decide) field
    have different := snapshotReceiver_separate owned targetOwner (by intro token; simp)
    obtain ⟨attrs,order,treeTyped⟩ := registry.attributes
    have frame := sourceShallowRestore_attributeFrame treeTyped restore
    exact ⟨_,by simpa only [readAttribute,frame] using field,sourceShallowRestore_data typed different restore⟩

theorem sourceUfInterleave_contents {before after : OwnedHeap} {tree : Nat} {saved : DfsRestoreInputs}
    {data : DfsSnapshotPayload} (registry : TreeFieldRegistry before tree)
    (memory : SnapshotSavedMemory before saved) (contents : UfDfsAuxiliaryContents before.heap saved data)
    (run : SourceUfDfsInterleaveRun tree saved before after) : UfDfsAuxiliaryRestored after.heap tree data := by
  obtain ⟨attrs,order,treeTyped⟩ := registry.attributes
  cases run with
  | @restore parent root parentRestored after sliced parentField pred rootField roots level =>
    have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) registry (by decide) parentField
    have separate := snapshotReceiver_separate memory.parentsOwned parentOwner (by intro token; simp)
    have parentResult := sourceShallowRestore_data contents.parents separate pred
    have first := sourceShallowRestore_attributeFrame treeTyped pred
    have rootBefore : readAttribute before.heap (.reference tree) "root_succ" = some (.reference root) := by
      simpa only [readAttribute,first] using rootField
    have rootOwner := treeFieldRegistry_readOwner (role := .rootChildren) registry (by decide) rootBefore
    have owners := sourceUfShallowRestore_owners pred
    have rootCurrent : parentRestored.owners root = some .rootChildren := by simpa only [owners] using rootOwner
    have rootSource := (sourceShallowRestore_arrayFrame contents.roots pred).trans contents.roots
    have rootResult := ufArraySlice_result rootSource roots
    have second := arrayMutation_attributes _ _ (arraySliceAssign_mutation roots) _ _ _ (first.trans treeTyped)
    have third := sourceOptionalLevelRestore_attributeFrame (second.trans (first.trans treeTyped)) level
    have sliceRegistry : TreeFieldRegistry (⟨sliced,parentRestored.owners⟩ : OwnedHeap) tree := by
      simpa only [owners] using treeFieldRegistry_heapFrame registry (second.trans first)
    have firstPrivate := sourceShallowRestore_privateFrame parentOwner (by intro token; simp) pred
    have secondPrivate := restoreSlice_privateFrame rootCurrent (by intro token; simp) roots
    have privateFrame := privateStorageFrame_trans firstPrivate secondPrivate
    have currentMemory := snapshotSavedMemory_privateFrame memory privateFrame
    have currentLevel := snapshotLevelContents_privateFrame contents.level memory.levelOwned privateFrame
    have parentSlice := arrayMutation_dictionary _ _ (arraySliceAssign_mutation roots) _ _ _ parentResult
    have parentCurrent : (⟨sliced,parentRestored.owners⟩ : OwnedHeap).owners parent = some .parentDictionary := by
      simpa only [owners] using parentOwner
    have parentFinal := sourceUfOptionalLevel_foreignFrame sliceRegistry parentCurrent (by decide) level
    have rootFinal := sourceOptionalLevelRestore_arrayFrame rootResult level
    exact ⟨⟨parent,by simpa only [readAttribute,third,second,first] using parentField,
        parentFinal.trans (parentSlice.trans parentResult)⟩,
      ⟨root,by simpa only [readAttribute,third,second] using rootField,rootFinal.trans rootResult⟩,
      sourceUfOptionalLevel_contents sliceRegistry currentMemory.levelOwned currentLevel level⟩

theorem sourceUfInsertionRestore_childAuxiliaryInputs
    {before captured probe prefixState childState : OwnedHeap} {self graph : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {data : UfInsertionPayload} {childRows : List UfSavedRow}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (reads : UfInsertionPayloadReads before.heap targets data)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe prefixState)
    (selection : ∀ row, row ∈ childRows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState) :
    UfDfsAuxiliaryContents childState.heap saved.dfs data.dfs := by
  have contents := (sourceUfInsertionCapture_savedValues reads capture).dfs
  have entry := sourceUfCapture_operations_prefix_entryMemory storage capture operations prefixRun
  have history := sourceUfInsertionCapture_history storage capture
  have rowOwners := sourceUfCapture_childRowOwners storage reads capture selection
  have currentRows : ∀ row, row ∈ childRows → prefixState.owners row.row = some (.childList row.key) := by
    simpa only [entry.2.2] using rowOwners
  have targetCaptured := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have targetCurrent : prefixState.owners targets.children = some .childDictionary := by
    simpa only [entry.2.2] using targetCaptured
  have frame := (sourceUfOldRowsRestore_entryFrame entry.1 currentRows (by intro key token; simp)
    targetCurrent (by intro token; simp) childRestore).1
  have parentProbe := sourceUfOperations_dictionaryFrame contents.parents operations
  have parentPrefix := sourceUfRestorePrefix_dictionaryFrame (parentProbe.trans contents.parents) prefixRun
  have rootProbe := sourceUfOperations_arrayFrame contents.roots operations
  have rootPrefix := sourceUfRestorePrefix_arrayFrame (rootProbe.trans contents.roots) prefixRun
  refine ⟨(frame _ _ entry.2.1.dfs.parentsOwned).1.trans (parentPrefix.trans (parentProbe.trans contents.parents)),
    (frame _ _ entry.2.1.dfs.rootsOwned).1.trans (rootPrefix.trans (rootProbe.trans contents.roots)),?_⟩
  cases payload : data.dfs.level with
  | none => simpa only [payload,SnapshotLevelContents] using contents.level
  | some pair =>
    obtain ⟨values,keys⟩ := pair
    have original := contents.level
    rw [payload] at original
    obtain ⟨address,reference,typed⟩ := original
    have owned := entry.2.1.dfs.levelOwned
    rw [reference] at owned
    have probeFrame := sourceUfOperations_dictionaryFrame typed operations
    have prefixFrame := sourceUfRestorePrefix_dictionaryFrame (probeFrame.trans typed) prefixRun
    exact ⟨address,reference,(frame _ 30 owned).1.trans (prefixFrame.trans (probeFrame.trans typed))⟩

theorem sourceUfInsertionRestore_interleaveAuxiliary
    {before captured probe prefixState childState after : OwnedHeap} {self graph : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {data : UfInsertionPayload} {childRows intervalRows : List UfSavedRow}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (reads : UfInsertionPayloadReads before.heap targets data)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe prefixState)
    (selection : ∀ row, row ∈ childRows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values)
    (childRestore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState)
    (intervalSelection : ∀ row, row ∈ intervalRows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values)
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState after) :
    UfDfsAuxiliaryRestored after.heap targets.tree data.dfs := by
  have inputs := sourceUfInsertionRestore_childAuxiliaryInputs storage reads capture operations prefixRun selection childRestore
  have memory := sourceUfCapture_prefix_restoreChild_entryMemory storage reads capture operations prefixRun
    selection intervalSelection childRestore
  exact sourceUfInterleave_contents memory.1 memory.2.1.dfs inputs interleave

end LNF.Reducible.DfsD3
