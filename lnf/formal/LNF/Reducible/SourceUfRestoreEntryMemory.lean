module

public import LNF.Reducible.SourceUfCaptureSavedMemory

public section

/-! Actual UF and prefix writes preserve saved container memory and the DFS
    field registry. Histories below are derived from source runs, not supplied
    rollback certificates. Scalar means no pointer-role field is selected. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfScalarWrites : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceUfScalarWrites state state
  | next {before middle after : OwnedHeap} {item : Nat} {name : String} {value : Value}
      (scalar : treePointerFieldRole name = none)
      (write : ownedTreeAttributeAssign before item name value = some middle)
      (tail : SourceUfScalarWrites middle after) : SourceUfScalarWrites before after

theorem sourceUfScalarWrites_trans {before middle after : OwnedHeap}
    (first : SourceUfScalarWrites before middle) (second : SourceUfScalarWrites middle after) :
    SourceUfScalarWrites before after := by
  induction first with
  | done => exact second
  | next scalar write tail ih => exact .next scalar write (ih second)

theorem sourceUfCompression_scalarWrites {before after : OwnedHeap} {root item : Nat}
    (run : SourceOfflineDsuCompressionRun root item before after) : SourceUfScalarWrites before after := by
  induction run with
  | done => exact .done _
  | next read guard assignmentRead write tail ih => exact .next (by decide) write ih

theorem sourceUfFindInternal_scalarWrites {before after : OwnedHeap} {item root : Nat}
    (run : SourceOfflineDsuFindInternalRun item before root after) : SourceUfScalarWrites before after := by
  cases run with
  | find walk compression => exact sourceUfCompression_scalarWrites compression

theorem sourceUfFind_scalarWrites {before after : OwnedHeap} {self : Nat} {key value : Int}
    (run : SourceOfflineDsuFindRun self key before value after) : SourceUfScalarWrites before after := by
  cases run with
  | find lookup internal valueRead => exact sourceUfFindInternal_scalarWrites internal

theorem sourceUfOrderedLink_scalarWrites {before after : OwnedHeap} {root1 root2 : Nat}
    (run : SourceOfflineDsuOrderedLinkRun root1 root2 before after) : SourceUfScalarWrites before after := by
  cases run with
  | same guard => exact .done _
  | different guard parent rank1Read rank2Read ranks => exact .next (by decide) parent (.done _)
  | equal guard parent rank1Read rank2Read ranks increment =>
    exact .next (by decide) parent (.next (by decide) increment (.done _))

theorem sourceUfOrderedUnion_scalarWrites {before after : OwnedHeap} {self : Nat} {key1 key2 : Int}
    (run : SourceOfflineDsuOrderedUnionRun self key1 key2 before after) : SourceUfScalarWrites before after := by
  cases run with
  | union lookup1 lookup2 find1 find2 link =>
    exact sourceUfScalarWrites_trans (sourceUfFindInternal_scalarWrites find1)
      (sourceUfScalarWrites_trans (sourceUfFindInternal_scalarWrites find2) (sourceUfOrderedLink_scalarWrites link))

theorem sourceUfOperations_scalarWrites {before after : OwnedHeap}
    (run : SourceUfOperationsRun before after) : SourceUfScalarWrites before after := by
  induction run with
  | done => exact .done _
  | find head tail ih => exact sourceUfScalarWrites_trans (sourceUfFind_scalarWrites head) ih
  | union head tail ih => exact sourceUfScalarWrites_trans (sourceUfOrderedUnion_scalarWrites head) ih

theorem sourceUfPrefix_scalarWrites {before after : OwnedHeap} {self tuple : Nat}
    (run : SourceUfInsertionRestorePrefixRun self tuple before after) : SourceUfScalarWrites before after := by
  cases run with
  | restore outerUnpack treeLocal intervalLocal reverseLocal snapshotLocal innerUnpack treeWrite intervalWrite reverseWrite =>
    exact .next (by decide) treeWrite (.next (by decide) intervalWrite (.next (by decide) reverseWrite (.done _)))

theorem sourceUfScalarWrites_owners {before after : OwnedHeap}
    (run : SourceUfScalarWrites before after) : after.owners = before.owners := by
  induction run with
  | done => rfl
  | next scalar write tail ih => exact ih.trans (ownedTreeAttributeAssign_owners write)

theorem sourceUfAttributeAssign_treeRegistry {before after : OwnedHeap} {item tree : Nat}
    {name : String} {value : Value}
    (registry : TreeFieldRegistry before tree) (scalar : treePointerFieldRole name = none)
    (write : ownedTreeAttributeAssign before item name value = some after) : TreeFieldRegistry after tree := by
  by_cases same : item = tree
  · subst item
    exact treeFieldRegistry_scalar registry scalar write
  · have frame := ufAttributeAssign_other (Ne.symm same) write
    have owners := ownedTreeAttributeAssign_owners write
    have current := treeFieldRegistry_heapFrame registry frame
    have stateEqual : (⟨after.heap,before.owners⟩ : OwnedHeap) = after := by
      cases after
      simp_all only [OwnedHeap.mk.injEq, true_and]
    exact stateEqual ▸ current

theorem sourceUfScalarWrites_treeRegistry {before after : OwnedHeap} {tree : Nat}
    (registry : TreeFieldRegistry before tree) (run : SourceUfScalarWrites before after) :
    TreeFieldRegistry after tree := by
  induction run with
  | done => exact registry
  | next scalar write tail ih => exact ih (sourceUfAttributeAssign_treeRegistry registry scalar write)

theorem sourceUfAttributeAssign_arrayRegistry {before after : OwnedHeap} {item dictionary : Nat}
    {name : String} {value : Value} {family : Int → StorageRole}
    (registry : ArrayCellRegistry before dictionary family)
    (write : ownedTreeAttributeAssign before item name value = some after) :
    ArrayCellRegistry after dictionary family := by
  obtain ⟨entries,order,typed⟩ := registry.typed
  have dictionaryFrame := ufAttributeAssign_dictionaryFrame typed write
  have owners := ownedTreeAttributeAssign_owners write
  refine ⟨⟨entries,order,dictionaryFrame.trans typed⟩,?_⟩
  intro key result read
  have old : readSubscript before.heap (.reference dictionary) (.integer key) = some result := by
    simpa only [readSubscript,dictionaryFrame] using read
  obtain ⟨cell,values,reference,owned,array⟩ := registry.cells key result old
  exact ⟨cell,values,reference,by simpa only [owners] using owned,
    (ufAttributeAssign_arrayFrame array write).trans array⟩

theorem sourceUfAttributeAssign_savedMemory {before after : OwnedHeap} {item : Nat}
    {name : String} {value : Value} {saved : UfInsertionSaved}
    (memory : UfInsertionSavedMemory before saved)
    (write : ownedTreeAttributeAssign before item name value = some after) : UfInsertionSavedMemory after saved := by
  have owners := ownedTreeAttributeAssign_owners write
  refine ⟨?_,by simpa only [owners] using memory.childRowsOwned,
    by simpa only [owners] using memory.intervalRowsOwned⟩
  exact ⟨by simpa only [owners] using memory.dfs.childrenOwned,
    sourceUfAttributeAssign_arrayRegistry memory.dfs.childCells write,
    by simpa only [owners] using memory.dfs.parentsOwned,
    by simpa only [owners] using memory.dfs.rootsOwned,
    by simpa only [owners] using memory.dfs.levelOwned,
    by simpa only [owners] using memory.dfs.intervalsOwned,
    sourceUfAttributeAssign_arrayRegistry memory.dfs.intervalCells write,
    by simpa only [owners] using memory.dfs.reverseOwned⟩

theorem sourceUfScalarWrites_savedMemory {before after : OwnedHeap} {saved : UfInsertionSaved}
    (memory : UfInsertionSavedMemory before saved) (run : SourceUfScalarWrites before after) :
    UfInsertionSavedMemory after saved := by
  induction run with
  | done => exact memory
  | next scalar write tail ih => exact ih (sourceUfAttributeAssign_savedMemory memory write)

theorem sourceUfCapture_operations_prefix_entryMemory {before captured probe after : OwnedHeap}
    {self graph : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe after) :
    TreeFieldRegistry after targets.tree ∧ UfInsertionSavedMemory after saved ∧ after.owners = captured.owners := by
  have capturedStorage := maintainedHistory_projection storage (sourceUfInsertionCapture_history storage capture)
  have actual := sourceUfScalarWrites_trans (sourceUfOperations_scalarWrites operations) (sourceUfPrefix_scalarWrites prefixRun)
  exact ⟨sourceUfScalarWrites_treeRegistry capturedStorage.core.fields actual,
    sourceUfScalarWrites_savedMemory (sourceUfInsertionCapture_savedMemory storage capture) actual,
    sourceUfScalarWrites_owners actual⟩

end LNF.Reducible.DfsD3
