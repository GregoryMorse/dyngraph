module

import LNF.Reducible.SourceUfDfsFields
public import LNF.Reducible.SourceUfInsertionLinks

public section

/-! Ownership of every remaining literal insertion snapshot container and
    each parent/rank tuple is derived from the actual fresh capture loop. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfLinkCaptureLoop_rowOwners {before after : OwnedHeap}
    {tree children intervals reverse graph forest list : Nat} {keys : List Int} {links : List UfSavedLink}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceUfLinkCaptureLoop forest list keys before links after) :
    ∀ link, link ∈ links → after.owners link.row = some (.privateStorage 91) := by
  induction run with
  | done => intro link member; simp at member
  | @next key keys link links before allocated after appended equal item parent rank tuple append tail ih =>
    have allocation : MaintainedBackendHistory tree children intervals reverse graph before allocated := .allocate tuple (.done _)
    have allocatedStorage := maintainedHistory_projection storage allocation
    have appendedHistory : MaintainedBackendHistory tree children intervals reverse graph allocated ⟨appended,allocated.owners⟩ :=
      .array (arrayAppend_mutation _ _ _ _ append) (.done _)
    have appendedStorage := maintainedHistory_projection allocatedStorage appendedHistory
    have headOwned : (⟨appended,allocated.owners⟩ : OwnedHeap).owners link.row = some (.privateStorage 91) :=
      (allocateOwned_new_role tuple).1
    have finalHead := maintainedHistory_oldOwners appendedStorage (sourceUfLinkCaptureLoop_history tail) _ _ headOwned
    intro selected member
    rcases List.mem_cons.mp member with same | rest
    · subst selected; exact finalHead
    · exact ih appendedStorage selected rest

theorem sourceUfLinksCapture_savedOwners {before after : OwnedHeap}
    {tree children intervals reverse graph forest list : Nat} {links : List UfSavedLink}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceUfLinksCaptureRun forest list before links after) :
    after.owners list = some (.privateStorage 90) ∧
    (∀ link, link ∈ links → after.owners link.row = some (.privateStorage 91)) := by
  cases run with
  | capture values allocation loop =>
    have history : MaintainedBackendHistory tree children intervals reverse graph _ _ := .allocate allocation (.done _)
    have current := maintainedHistory_projection storage history
    exact ⟨maintainedHistory_oldOwners current (sourceUfLinkCaptureLoop_history loop) _ _ (allocateOwned_new_role allocation).1,
      sourceUfLinkCaptureLoop_rowOwners current loop⟩

structure UfInsertionOuterSavedMemory (state : OwnedHeap) (saved : UfInsertionSaved) (links : List UfSavedLink) : Prop where
  forest : state.owners saved.forestValues = some (.privateStorage 30)
  linksOwned : state.owners saved.linksList = some (.privateStorage 90)
  rows : ∀ link, link ∈ links → state.owners link.row = some (.privateStorage 91)
  parents : state.owners saved.parentValues = some (.privateStorage 30)
  types : state.owners saved.typeValues = some (.privateStorage 30)
  counts : state.owners saved.countValues = some (.privateStorage 31)
  tuple : state.owners saved.tuple = some (.privateStorage 92)

theorem sourceUfInsertionCapture_outerSavedMemory {before after : OwnedHeap}
    {self graph : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (run : SourceUfInsertionCaptureRun self targets saved before links after) : UfInsertionOuterSavedMemory after saved links := by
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
    have sChild := maintainedHistory_projection sDfs hChild
    have sInt := maintainedHistory_projection sChild hInt
    have sForest := maintainedHistory_projection sInt hForest
    have sLinks := maintainedHistory_projection sForest hLinks
    have sParents := maintainedHistory_projection sLinks hParents
    have sTypes := maintainedHistory_projection sParents hTypes
    have sCounts := maintainedHistory_projection sTypes hCounts
    have lateTypes := maintainedBackendHistory_trans hCounts hReturn
    have lateParents := maintainedBackendHistory_trans hTypes lateTypes
    have lateLinks := maintainedBackendHistory_trans hParents lateParents
    have lateForest := maintainedBackendHistory_trans hLinks lateLinks
    have linkOwners := sourceUfLinksCapture_savedOwners sForest linkCopy
    exact ⟨maintainedHistory_oldOwners sForest lateForest _ _ (snapshotShallow_targetOwner forestCopy),
      maintainedHistory_oldOwners sLinks lateLinks _ _ linkOwners.1,
      fun link member => maintainedHistory_oldOwners sLinks lateLinks _ _ (linkOwners.2 link member),
      maintainedHistory_oldOwners sParents lateParents _ _ (snapshotShallow_targetOwner parentsCopy),
      maintainedHistory_oldOwners sTypes lateTypes _ _ (snapshotShallow_targetOwner typesCopy),
      maintainedHistory_oldOwners sCounts hReturn _ _ (snapshotList_targetOwner countsCopy),
      (allocateOwned_new_role returnTuple).1⟩

end LNF.Reducible.DfsD3
