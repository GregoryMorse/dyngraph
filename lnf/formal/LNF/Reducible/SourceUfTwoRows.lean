module

public import LNF.Reducible.SourceUfChildRestoreEntry

public section

/-! Literal prefix/child/pred-root-level/interval composition. Ordinary BEFORE
    storage derives receiver roles; native foreign-owner frames preserve the
    already restored child dictionary and arrays. No unchanged AFTER premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfShallowRestore_roleFrame {before after : OwnedHeap} {target source : Nat} {role : StorageRole}
    (owned : before.owners target = some role)
    (run : SourceShallowDictionaryRestoreRun target source before after) :
    RoleHeapFrame before.owners before.heap after.heap role := by
  cases run with
  | @restore cleared afterHeap clear update =>
    obtain ⟨entries,order,typed⟩ := snapshotDictionaryClear_beforeType clear
    have first := dictionaryClear_roleFrame typed owned clear
    have second : RoleHeapFrame before.owners cleared afterHeap role := by
      cases targetTyped : cleared target <;> simp [dictionaryUpdate,targetTyped] at update
      rename_i object
      cases object <;> try simp at update
      cases sourceTyped : cleared source <;> simp [sourceTyped] at update
      rename_i sourceObject
      cases sourceObject <;> try simp at update
      rw [← update]
      exact replaceOwned_roleFrame _ owned
    intro address other old different
    exact (second address other old different).trans (first address other old different)

theorem sourceUfOptionalLevel_owners {before after : OwnedHeap} {tree : Nat} {source : Value}
    (run : SourceOptionalLevelRestoreRun tree source before after) : after.owners = before.owners := by
  cases run with
  | skipped => rfl
  | enabled field restore => exact sourceUfShallowRestore_owners restore

theorem sourceUfOptionalLevel_foreignFrame {before after : OwnedHeap} {tree address : Nat} {source : Value}
    {role : StorageRole} (registry : TreeFieldRegistry before tree)
    (owned : before.owners address = some role) (different : role ≠ .levelDictionary)
    (run : SourceOptionalLevelRestoreRun tree source before after) : after.heap address = before.heap address := by
  cases run with
  | skipped => rfl
  | enabled field restore =>
    exact sourceUfShallowRestore_roleFrame
      (treeFieldRegistry_readOwner (role := .levelDictionary) registry (by decide) field) restore _ _ owned different

theorem sourceUfInterleave_owners {before after : OwnedHeap} {tree : Nat} {snapshot : DfsRestoreInputs}
    (run : SourceUfDfsInterleaveRun tree snapshot before after) : after.owners = before.owners := by
  cases run with
  | restore parentField pred rootField roots level =>
    have first := sourceUfShallowRestore_owners pred
    have second := sourceUfOptionalLevel_owners level
    exact second.trans first

theorem sourceUfInterleave_foreignFrame {before after : OwnedHeap} {tree address : Nat}
    {snapshot : DfsRestoreInputs} {role : StorageRole}
    (registry : TreeFieldRegistry before tree) (owned : before.owners address = some role)
    (nonParent : role ≠ .parentDictionary) (nonRoot : role ≠ .rootChildren) (nonLevel : role ≠ .levelDictionary)
    (run : SourceUfDfsInterleaveRun tree snapshot before after) : after.heap address = before.heap address := by
  obtain ⟨entries,order,treeTyped⟩ := registry.attributes
  cases run with
  | @restore parent root parentRestored after sliced parentField pred rootField roots level =>
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) registry (by decide) parentField
    have first := sourceUfShallowRestore_roleFrame parentOwned pred _ _ owned nonParent
    have treeFrame := sourceShallowRestore_attributeFrame treeTyped pred
    have rootAtBefore : readAttribute before.heap (.reference tree) "root_succ" = some (.reference root) := by
      simpa only [readAttribute,treeFrame] using rootField
    have rootOwned := treeFieldRegistry_readOwner (role := .rootChildren) registry (by decide) rootAtBefore
    have different := storage_roles_separate before.owners address root role .rootChildren owned rootOwned nonRoot
    have second := ufArraySlice_other different roots
    have ownerEqual := sourceUfShallowRestore_owners pred
    have treeSlice := arrayMutation_attributes _ _ (arraySliceAssign_mutation roots) _ _ _ (treeFrame.trans treeTyped)
    have currentRegistry : TreeFieldRegistry ⟨sliced,parentRestored.owners⟩ tree := by
      simpa only [ownerEqual] using treeFieldRegistry_heapFrame registry (treeSlice.trans treeFrame)
    have currentOwned : (⟨sliced,parentRestored.owners⟩ : OwnedHeap).owners address = some role := by
      simpa only [ownerEqual] using owned
    exact (sourceUfOptionalLevel_foreignFrame currentRegistry currentOwned nonLevel level).trans (second.trans first)

theorem sourceUfOldRowsRestore_dictionaryType {before after : OwnedHeap} {target oldRows savedRows address : Nat}
    {rows : List UfSavedRow} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceUfOldRowsRestoreRun target oldRows savedRows rows before after) :
    ∃ entries order, after.heap address = some (.dictionary entries order) := by
  cases run with
  | restore rowsRun dictionaryRun =>
    cases rowsRun with
    | restore iteration keys loop =>
      exact sourceShallowRestore_dictionaryType ⟨_,_,(sourceUfSavedRowsRestoreLoop_dictionaryFrame typed loop).trans typed⟩ dictionaryRun

theorem sourceUfOldRowsRestore_foreignFrame {before after : OwnedHeap} {target oldRows savedRows address : Nat}
    {rows : List UfSavedRow} {family : Int → StorageRole} {role targetRole : StorageRole}
    (owned : before.owners address = some role)
    (rowOwners : ∀ row, row ∈ rows → before.owners row.row = some (family row.key))
    (differentRows : ∀ key, role ≠ family key)
    (targetOwner : before.owners target = some targetRole) (differentTarget : role ≠ targetRole)
    (run : SourceUfOldRowsRestoreRun target oldRows savedRows rows before after) : after.heap address = before.heap address := by
  cases run with
  | restore rowsRun dictionaryRun =>
    cases rowsRun with
    | restore iteration keys loop =>
      have first := sourceUfSavedRowsRestoreLoop_other
        (fun row member => storage_roles_separate before.owners address row.row role (family row.key)
          owned (rowOwners row member) (differentRows row.key)) loop
      have owners := sourceUfSavedRowsRestoreLoop_owners loop
      have currentOwned : _ := owned
      have currentTarget : _ := targetOwner
      rw [← owners] at currentOwned currentTarget
      exact (sourceUfShallowRestore_roleFrame currentTarget dictionaryRun _ _ currentOwned differentTarget).trans first

theorem sourceUfCapture_intervalRowOwners {before captured : OwnedHeap} {self graph : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {data : UfInsertionPayload} {rows : List UfSavedRow}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (reads : UfInsertionPayloadReads before.heap targets data)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (selection : ∀ row, row ∈ rows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values) :
    ∀ row, row ∈ rows → captured.owners row.row = some (.intervalList row.key) := by
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have history := sourceUfInsertionCapture_history storage capture
  obtain ⟨clock⟩ := storage.core.clock
  intro row member
  have oldRead : readSubscript before.heap (.reference targets.intervals) (.integer row.key) = some (.reference row.row) := by
    simpa only [readSubscript,reads.intervals,contents.intervals] using (selection row member).1
  obtain ⟨address,reference,owned⟩ := clock.cellsOwned _ _ oldRead
  have equal := Value.reference.inj reference
  subst address
  exact maintainedHistory_oldOwners storage history _ _ owned

theorem sourceUfInsertionRestore_twoRows
    {before captured probe prefixState childState interState after : OwnedHeap}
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
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState after) :
    after.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → after.heap address = before.heap address) ∧
    after.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → after.heap address = before.heap address) := by
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have separation := sourceUfInsertionCapture_rowDictionariesSeparate reads capture
  have prefixFrames := sourceUfInsertionRestore_prefixRowsFrame reads capture operations childSelection prefixRun
  have childResult := sourceUfInsertionRestore_capturedChildRows reads capture childSelection prefixFrames.1
    prefixFrames.2.1 (prefixFrames.2.2.trans reads.children) separation.1 childComplete childRestore
  have childMemory := sourceUfCapture_prefix_restoreChild_entryMemory storage reads capture operations prefixRun
    childSelection intervalSelection childRestore
  have childOwnersCaptured := sourceUfCapture_childRowOwners storage reads capture childSelection
  have childOwners : ∀ row, row ∈ childRows → childState.owners row.row = some (.childList row.key) := by
    simpa only [childMemory.2.2.1] using childOwnersCaptured
  have childDomain := (sourceUfCapture_savedRowsDomain reads capture).1 childRows childSelection
  have childReads : UfOriginalRowsReads childState.heap childRows := by
    intro row member
    have selected := (childSelection row member).1
    have ref : data.childRefs row.key = some (.reference row.row) := by
      simpa only [readSubscript,contents.children] using selected
    exact (childResult.2 row.key row.row ref).trans (childDomain.1 row member)
  have intervalArraysOwned : ∀ row, row ∈ intervalRows → childState.owners row.source = some (.privateStorage 34) := by
    intro row member
    have savedMemory := sourceUfInsertionCapture_savedMemory storage capture
    obtain ⟨cell,values,reference,owned,array⟩ := savedMemory.dfs.intervalCells.cells _ _ (intervalSelection row member).2.1
    have equal := Value.reference.inj reference
    subst cell
    simpa only [childMemory.2.2.1] using owned
  have interFrames := sourceUfInsertionRestore_interleavedRowsFrame childMemory.1 childReads childOwners
    childMemory.2.1.intervalRowsOwned intervalArraysOwned interleave
  have protectedDictionary := interFrames.2.1.trans childMemory.2.2.2.1
  have protectedArrays : ∀ row, row ∈ intervalRows → interState.heap row.source = captured.heap row.source := by
    intro row member
    exact (interFrames.2.2 row member).trans (childMemory.2.2.2.2 row member)
  have operationFrames := sourceUfInsertionRestore_rowEntryFrames reads capture operations
  have intervalAtPrefix := sourceUfRestorePrefix_dictionaryFrame (operationFrames.2.2.2.1.trans reads.intervals) prefixRun
  obtain ⟨live,liveOrder,intervalAtChild⟩ := sourceUfOldRowsRestore_dictionaryType
    (intervalAtPrefix.trans (operationFrames.2.2.2.1.trans reads.intervals)) childRestore
  obtain ⟨clock⟩ := storage.core.clock
  have intervalOwnerBefore : before.owners targets.intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  have history := sourceUfInsertionCapture_history storage capture
  have intervalOwnerCaptured := maintainedHistory_oldOwners storage history _ _ intervalOwnerBefore
  have intervalOwnerChild : childState.owners targets.intervals = some .intervalDictionary := by
    simpa only [childMemory.2.2.1] using intervalOwnerCaptured
  have intervalFrame := sourceUfInterleave_foreignFrame childMemory.1 intervalOwnerChild (by simp) (by simp) (by simp) interleave
  have intervalResult := sourceUfInsertionRestore_capturedIntervalRows reads capture intervalSelection protectedDictionary
    protectedArrays (intervalFrame.trans intervalAtChild) separation.2 intervalComplete intervalRestore
  have interOwners := sourceUfInterleave_owners interleave
  have intervalOwnersCaptured := sourceUfCapture_intervalRowOwners storage reads capture intervalSelection
  have intervalOwners : ∀ row, row ∈ intervalRows → interState.owners row.row = some (.intervalList row.key) := by
    simpa only [interOwners,childMemory.2.2.1] using intervalOwnersCaptured
  have intervalTargetOwner : interState.owners targets.intervals = some .intervalDictionary := by
    simpa only [interOwners] using intervalOwnerChild
  have childOwnerCaptured := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have childOwnerChild : childState.owners targets.children = some .childDictionary := by
    simpa only [childMemory.2.2.1] using childOwnerCaptured
  have childDictionaryFrame := sourceUfInterleave_foreignFrame childMemory.1 childOwnerChild (by simp) (by simp) (by simp) interleave
  have childOwnerInter : interState.owners targets.children = some .childDictionary := by
    simpa only [interOwners] using childOwnerChild
  refine ⟨(sourceUfOldRowsRestore_foreignFrame childOwnerInter intervalOwners (by intro key; simp)
      intervalTargetOwner (by simp) intervalRestore).trans (childDictionaryFrame.trans childResult.1),?_,intervalResult.1,intervalResult.2⟩
  intro key address ref
  have oldRead : readSubscript before.heap (.reference targets.children) (.integer key) = some (.reference address) := by
    simpa only [readSubscript,reads.children] using ref
  obtain ⟨cell,values,reference,owned,array⟩ := storage.core.children.cells _ _ oldRead
  have equal := Value.reference.inj reference
  subst cell
  have capturedOwner := maintainedHistory_oldOwners storage history _ _ owned
  have childOwner : childState.owners address = some (.childList key) := by
    simpa only [childMemory.2.2.1] using capturedOwner
  have interFrame := sourceUfInterleave_foreignFrame childMemory.1 childOwner (by simp) (by simp) (by simp) interleave
  have currentOwner : interState.owners address = some (.childList key) := by
    simpa only [interOwners] using childOwner
  exact (sourceUfOldRowsRestore_foreignFrame currentOwner intervalOwners (by intro node; simp)
    intervalTargetOwner (by simp) intervalRestore).trans (interFrame.trans (childResult.2 key address ref))

end LNF.Reducible.DfsD3
