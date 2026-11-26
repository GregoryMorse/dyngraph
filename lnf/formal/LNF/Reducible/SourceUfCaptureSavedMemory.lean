module

public import LNF.Reducible.SourceUfRestoreInterleave

public section

/-! Capture-derived saved ownership for the two-row composition. The existing
    maintained history is produced by actual capture operations, including UF
    link tuple allocation/append; it is not supplied as a successful result. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfLinkCaptureLoop_history {before after : OwnedHeap}
    {tree children intervals reverse graph forest list : Nat} {keys : List Int} {links : List UfSavedLink}
    (run : SourceUfLinkCaptureLoop forest list keys before links after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  induction run with
  | done => exact .done _
  | next keyEqual item parent rank tuple append tail ih =>
    exact .allocate tuple (.array (arrayAppend_mutation _ _ _ _ append) ih)

theorem sourceUfLinksCapture_history {before after : OwnedHeap}
    {tree children intervals reverse graph forest list : Nat} {links : List UfSavedLink}
    (run : SourceUfLinksCaptureRun forest list before links after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | capture values listAllocation loop => exact .allocate listAllocation (sourceUfLinkCaptureLoop_history loop)

theorem sourceUfInsertionCapture_history {before after : OwnedHeap}
    {self graph : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (run : SourceUfInsertionCaptureRun self targets saved before links after) :
    MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse graph before after := by
  cases run with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    exact maintainedBackendHistory_trans (sourceDfsSnapshot_history storage dfs)
      (maintainedBackendHistory_trans (snapshotShallow_history childCopy)
        (maintainedBackendHistory_trans (snapshotShallow_history intCopy)
          (maintainedBackendHistory_trans (snapshotShallow_history forestCopy)
            (maintainedBackendHistory_trans (sourceUfLinksCapture_history linkCopy)
              (maintainedBackendHistory_trans (snapshotShallow_history parentsCopy)
                (maintainedBackendHistory_trans (snapshotShallow_history typesCopy)
                  (maintainedBackendHistory_trans (snapshotList_history countsCopy) (.allocate returnTuple (.done _)))))))))

structure UfInsertionSavedMemory (state : OwnedHeap) (saved : UfInsertionSaved) : Prop where
  dfs : SnapshotSavedMemory state saved.dfs
  childRowsOwned : state.owners saved.childRows = some (.privateStorage 30)
  intervalRowsOwned : state.owners saved.intervalRows = some (.privateStorage 30)

theorem sourceUfInsertionCapture_savedMemory {before after : OwnedHeap}
    {self graph : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (run : SourceUfInsertionCaptureRun self targets saved before links after) : UfInsertionSavedMemory after saved := by
  cases run with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    rename_i d c i f l p t n
    have hDfs := sourceDfsSnapshot_history storage dfs
    have sDfs := maintainedHistory_projection storage hDfs
    have hChild := snapshotShallow_history (tree := targets.tree) (children := targets.children)
      (intervals := targets.intervals) (reverse := targets.reverse) (graph := graph) childCopy
    have hInt := snapshotShallow_history (tree := targets.tree) (children := targets.children)
      (intervals := targets.intervals) (reverse := targets.reverse) (graph := graph) intCopy
    have hForest := snapshotShallow_history (tree := targets.tree) (children := targets.children)
      (intervals := targets.intervals) (reverse := targets.reverse) (graph := graph) forestCopy
    have hLinks := sourceUfLinksCapture_history (tree := targets.tree) (children := targets.children)
      (intervals := targets.intervals) (reverse := targets.reverse) (graph := graph) linkCopy
    have hParents := snapshotShallow_history (tree := targets.tree) (children := targets.children)
      (intervals := targets.intervals) (reverse := targets.reverse) (graph := graph) parentsCopy
    have hTypes := snapshotShallow_history (tree := targets.tree) (children := targets.children)
      (intervals := targets.intervals) (reverse := targets.reverse) (graph := graph) typesCopy
    have hCounts := snapshotList_history (tree := targets.tree) (children := targets.children)
      (intervals := targets.intervals) (reverse := targets.reverse) (graph := graph) countsCopy
    have hReturn : MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse graph _ _ :=
      .allocate returnTuple (.done _)
    have lateInt := maintainedBackendHistory_trans hForest
      (maintainedBackendHistory_trans hLinks (maintainedBackendHistory_trans hParents
        (maintainedBackendHistory_trans hTypes (maintainedBackendHistory_trans hCounts hReturn))))
    have lateChild := maintainedBackendHistory_trans hInt lateInt
    have suffix := maintainedBackendHistory_trans hChild lateChild
    have frame := existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame childCopy)
      (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame intCopy)
        (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame forestCopy)
          (existingObjects_trans (sourceUfLinksCapture_existingFrame linkCopy)
            (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame parentsCopy)
              (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame typesCopy)
                (existingObjects_trans (sourceSnapshotList_existingFrame countsCopy) (allocateOwned_existingObjects returnTuple)))))))
    have privateFrame : PrivateStorageFrame d after := by
      intro address token owned
      obtain ⟨object,typed⟩ := sDfs.core.live address (.privateStorage token) owned
      exact ⟨frame _ _ typed,(maintainedHistory_oldOwners sDfs suffix _ _ owned).trans owned.symm⟩
    have sChild := maintainedHistory_projection sDfs hChild
    have sInt := maintainedHistory_projection sChild hInt
    exact ⟨snapshotSavedMemory_privateFrame (sourceDfsSnapshot_savedMemory storage dfs) privateFrame,
      maintainedHistory_oldOwners sChild lateChild _ _ (snapshotShallow_targetOwner childCopy),
      maintainedHistory_oldOwners sInt lateInt _ _ (snapshotShallow_targetOwner intCopy)⟩

end LNF.Reducible.DfsD3
