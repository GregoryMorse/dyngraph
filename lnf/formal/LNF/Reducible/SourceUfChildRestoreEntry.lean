module

public import LNF.Reducible.SourceUfRestoreEntryMemory

public section

/-! Derive child-row mutation receiver roles from BEFORE storage and actual
    capture selection. The literal child slice loop/clear-update then frames
    saved interval inputs and the current tree field registry. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfSavedRowsRestoreLoop_owners {before after : OwnedHeap} {oldRows savedRows : Nat}
    {rows : List UfSavedRow} (run : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before after) :
    after.owners = before.owners := by
  induction run with
  | done => rfl
  | next head tail ih => cases head; exact ih

theorem sourceUfSavedRowsRestoreLoop_privateFrame {before after : OwnedHeap} {oldRows savedRows : Nat}
    {rows : List UfSavedRow} {family : Int → StorageRole}
    (owned : ∀ row, row ∈ rows → before.owners row.row = some (family row.key))
    (nonPrivate : ∀ key token, .privateStorage token ≠ family key)
    (run : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before after) : PrivateStorageFrame before after := by
  induction run with
  | done => exact fun _ _ _ => ⟨rfl,rfl⟩
  | next head tail ih =>
    cases head with
    | restore targetRead sourceRead slice =>
      have first := restoreSlice_privateFrame (owned _ (by simp)) (nonPrivate _) slice
      have rest := ih (fun row member => owned row (List.mem_cons_of_mem _ member))
      exact privateStorageFrame_trans first rest

theorem sourceUfSavedRowsRestoreLoop_treeRegistry {before after : OwnedHeap} {oldRows savedRows tree : Nat}
    {rows : List UfSavedRow} (registry : TreeFieldRegistry before tree)
    (run : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before after) : TreeFieldRegistry after tree := by
  induction run with
  | done => exact registry
  | next head tail ih =>
    cases head with
    | restore targetRead sourceRead slice =>
      obtain ⟨entries,order,typed⟩ := registry.attributes
      exact ih (treeFieldRegistry_heapFrame registry
        (arrayMutation_attributes _ _ (arraySliceAssign_mutation slice) _ _ _ typed))

theorem sourceUfOldRowsRestore_entryFrame {before after : OwnedHeap} {target oldRows savedRows tree : Nat}
    {rows : List UfSavedRow} {family : Int → StorageRole} {role : StorageRole}
    (registry : TreeFieldRegistry before tree)
    (rowOwners : ∀ row, row ∈ rows → before.owners row.row = some (family row.key))
    (rowsNonPrivate : ∀ key token, .privateStorage token ≠ family key)
    (targetOwner : before.owners target = some role)
    (targetNonPrivate : ∀ token, .privateStorage token ≠ role)
    (run : SourceUfOldRowsRestoreRun target oldRows savedRows rows before after) :
    PrivateStorageFrame before after ∧ TreeFieldRegistry after tree ∧ after.owners = before.owners := by
  cases run with
  | @restore middle after rowsRun dictionaryRun =>
    cases rowsRun with
    | restore iteration keys loop =>
      have first := sourceUfSavedRowsRestoreLoop_privateFrame rowOwners rowsNonPrivate loop
      have registryMid := sourceUfSavedRowsRestoreLoop_treeRegistry registry loop
      have owners := sourceUfSavedRowsRestoreLoop_owners loop
      have currentOwner : _ := targetOwner
      rw [← owners] at currentOwner
      have second := sourceShallowRestore_privateFrame currentOwner targetNonPrivate dictionaryRun
      have ownersAfter := sourceUfShallowRestore_owners dictionaryRun
      obtain ⟨entries,order,typed⟩ := registryMid.attributes
      have registryEnd := treeFieldRegistry_heapFrame registryMid (sourceShallowRestore_attributeFrame typed dictionaryRun)
      have stateEqual : (⟨after.heap, middle.owners⟩ : OwnedHeap) = after := by
        cases after
        simp_all only
      exact ⟨privateStorageFrame_trans first second,stateEqual ▸ registryEnd,ownersAfter.trans owners⟩

theorem sourceUfCapture_childRowOwners {before captured : OwnedHeap} {self graph : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {data : UfInsertionPayload} {rows : List UfSavedRow}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (reads : UfInsertionPayloadReads before.heap targets data)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (selection : ∀ row, row ∈ rows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values) :
    ∀ row, row ∈ rows → captured.owners row.row = some (.childList row.key) := by
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have history := sourceUfInsertionCapture_history storage capture
  intro row member
  have oldRead : readSubscript before.heap (.reference targets.children) (.integer row.key) = some (.reference row.row) := by
    simpa only [readSubscript,reads.children,contents.children] using (selection row member).1
  obtain ⟨address,values,reference,owned,typed⟩ := storage.core.children.cells _ _ oldRead
  have equal := Value.reference.inj reference
  subst address
  exact maintainedHistory_oldOwners storage history _ _ owned

theorem sourceUfCapture_prefix_restoreChild_entryMemory {before captured probe prefixState after : OwnedHeap}
    {self graph : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {data : UfInsertionPayload} {rows intervalRows : List UfSavedRow}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (reads : UfInsertionPayloadReads before.heap targets data)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe prefixState)
    (selection : ∀ row, row ∈ rows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values)
    (intervalSelection : ∀ row, row ∈ intervalRows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values)
    (restore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children rows prefixState after) :
    TreeFieldRegistry after targets.tree ∧ UfInsertionSavedMemory after saved ∧
    after.owners = captured.owners ∧ after.heap saved.intervalRows = captured.heap saved.intervalRows ∧
    (∀ row, row ∈ intervalRows → after.heap row.source = captured.heap row.source) := by
  have entry := sourceUfCapture_operations_prefix_entryMemory storage capture operations prefixRun
  have oldOwners := sourceUfCapture_childRowOwners storage reads capture selection
  have currentOwners : ∀ row, row ∈ rows → prefixState.owners row.row = some (.childList row.key) := by
    simpa only [entry.2.2] using oldOwners
  have history := sourceUfInsertionCapture_history storage capture
  have targetOwner := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have currentTarget : prefixState.owners targets.children = some .childDictionary := by
    simpa only [entry.2.2] using targetOwner
  have frame := sourceUfOldRowsRestore_entryFrame entry.1 currentOwners (by intro key token; simp)
    currentTarget (by intro token; simp) restore
  have memory : UfInsertionSavedMemory after saved := ⟨snapshotSavedMemory_privateFrame entry.2.1.dfs frame.1,
    (frame.1 _ _ entry.2.1.childRowsOwned).2.trans entry.2.1.childRowsOwned,
    (frame.1 _ _ entry.2.1.intervalRowsOwned).2.trans entry.2.1.intervalRowsOwned⟩
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have frames := sourceUfInsertionRestore_rowEntryFrames reads capture operations
  have dictionaryAtPrefix := (sourceUfRestorePrefix_dictionaryFrame (frames.2.1.trans contents.intervals) prefixRun).trans frames.2.1
  refine ⟨frame.2.1,memory,frame.2.2.trans entry.2.2,
    (frame.1 _ _ entry.2.1.intervalRowsOwned).1.trans dictionaryAtPrefix,?_⟩
  intro row member
  have selected := (intervalSelection row member).2.1
  have capturedMemory := sourceUfInsertionCapture_savedMemory storage capture
  obtain ⟨cell,values,reference,owned,array⟩ := capturedMemory.dfs.intervalCells.cells _ _ selected
  have equal := Value.reference.inj reference
  subst cell
  have currentOwned : prefixState.owners row.source = some (.privateStorage 34) := by
    simpa only [entry.2.2] using owned
  have operationFrame := sourceUfOperations_arrayFrame array operations
  have prefixFrame := sourceUfRestorePrefix_arrayFrame (operationFrame.trans array) prefixRun
  exact (frame.1 _ _ currentOwned).1.trans (prefixFrame.trans operationFrame)

end LNF.Reducible.DfsD3
