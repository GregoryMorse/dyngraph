module

public import LNF.Reducible.SourceUfDryRejectRows

public section

/-! Actual child block/interleave protects saved interval inputs after rejection
    cleanup. Row selection is derived by native ghost normalization; no caller
    interval-selection or desired content/frame premise is needed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfDryReject_restoreChild_entryMemory {before captured registered inserted probed dryAfter cleaned after : OwnedHeap}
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
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after)
    {rows : List UfSavedRow} {restored : OwnedHeap}
    (restore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children rows after restored) :
    PrivateStorageFrame after restored ∧ TreeFieldRegistry restored targets.tree ∧ restored.owners = after.owners := by
  have frames := sourceUfDryReject_restorePrefix_savedRowFrames storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun
  have current := sourceUfDryReject_restorePrefix_storage storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have normalized := sourceUfOldRowsRestoreRun_normalized contents.children contents.dfs.children
    frames.1 frames.2.2.1 restore
  have originalOwners := sourceUfCapture_childRowOwners storage reads capture normalized.2
  have rowOwners : ∀ row, row ∈ ufNormalizeSavedRows data.dfs.children rows →
      after.owners row.row = some (.childList row.key) :=
    fun row member => current.2.2 _ _ (originalOwners row member)
  have history := sourceUfInsertionCapture_history storage capture
  have targetOwner := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  exact sourceUfOldRowsRestore_entryFrame current.2.1 rowOwners
    (by intro key token; simp) (current.2.2 _ _ targetOwner) (by intro token; simp) normalized.1

theorem sourceUfDryReject_interleave_intervalNormalization {before captured registered inserted probed dryAfter cleaned after : OwnedHeap}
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
    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after)
    {rows : List UfSavedRow} {restored : OwnedHeap}
    (restore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children rows after restored)
    {interState rowState : OwnedHeap} {intervalRows : List UfSavedRow}
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs restored interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState) :
    SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals
      (ufNormalizeSavedRows data.dfs.intervals intervalRows) interState rowState ∧
    ∀ row, row ∈ ufNormalizeSavedRows data.dfs.intervals intervalRows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values := by
  have childFrame := sourceUfDryReject_restoreChild_entryMemory storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun restore
  have prefixInputs := sourceUfDryReject_restorePrefix_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun
  have prefixFrames := sourceUfDryReject_restorePrefix_savedRowFrames storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun
  have interFrame := sourceUfInterleave_privateFrame childFrame.2.1 interleave
  have oldChild := childFrame.1 _ _ prefixInputs.1.intervalRowsOwned
  have savedChild := childFrame.1 _ _ prefixInputs.1.dfs.intervalsOwned
  have oldInter := interFrame _ _ (oldChild.2.trans prefixInputs.1.intervalRowsOwned)
  have savedInter := interFrame _ _ (savedChild.2.trans prefixInputs.1.dfs.intervalsOwned)
  have oldProtected := oldInter.1.trans (oldChild.1.trans prefixFrames.2.1)
  have savedProtected := savedInter.1.trans (savedChild.1.trans prefixFrames.2.2.2.1)
  have capturedContents := sourceUfInsertionCapture_savedValues reads capture
  exact sourceUfOldRowsRestoreRun_normalized capturedContents.intervals capturedContents.dfs.intervals
    oldProtected savedProtected intervalRestore

end LNF.Reducible.DfsD3
