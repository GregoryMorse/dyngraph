import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
raw=(f/'SourceUfDryRejectRows.lean').read_text()
t=raw.split('theorem sourceUfDryReject_restorePrefix_childrenNormalized',1)[1].split(' :\n    restored.heap',1)[0]
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun'
s='''import LNF.Reducible.SourceUfDryRejectRows

/-! Actual child block/interleave protects saved interval inputs after rejection
    cleanup. Row selection is derived by native ghost normalization; no caller
    interval-selection or desired content/frame premise is needed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''
s+='theorem sourceUfDryReject_restoreChild_entryMemory'+t+''' :
    PrivateStorageFrame after restored ∧ TreeFieldRegistry restored targets.tree ∧ restored.owners = after.owners := by
'''
s+='  have frames := sourceUfDryReject_restorePrefix_savedRowFrames '+args+'\n'
s+='  have current := sourceUfDryReject_restorePrefix_storage '+args+'\n'
s+='''  have contents := sourceUfInsertionCapture_savedValues reads capture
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

'''
s+='theorem sourceUfDryReject_interleave_intervalNormalization'+t+'''
    {interState rowState : OwnedHeap} {intervalRows : List UfSavedRow}
    (interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs restored interState)
    (intervalRestore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState) :
    SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals
      (ufNormalizeSavedRows data.dfs.intervals intervalRows) interState rowState ∧
    ∀ row, row ∈ ufNormalizeSavedRows data.dfs.intervals intervalRows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values := by
'''
s+='  have childFrame := sourceUfDryReject_restoreChild_entryMemory '+args+' restore\n'
s+='  have prefixInputs := sourceUfDryReject_restorePrefix_savedInputs '+args+'\n'
s+='  have prefixFrames := sourceUfDryReject_restorePrefix_savedRowFrames '+args+'\n'
s+='''  have interFrame := sourceUfInterleave_privateFrame childFrame.2.1 interleave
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
'''
(f/'SourceUfDryRejectChildEntry.lean').write_text(s)
