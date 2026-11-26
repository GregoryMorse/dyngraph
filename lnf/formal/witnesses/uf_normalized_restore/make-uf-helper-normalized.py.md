import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
old=(f/'SourceUfInsertionRestoreRun.lean').read_text()
start=old.index('theorem sourceUfDryCall_restoreHelper_observations')
pre=old[:start].replace('import LNF.Reducible.SourceUfDryCallRestoreReferences','import LNF.Reducible.SourceUfNormalizedRows')
pre=pre[0:pre.index('inductive SourceUfInsertionRestoreRun')]+old[old.index('private theorem snapshotTupleValues_injective'):start]
pre=pre.replace('Literal normal execution of the prepared complete restore helper. Both tuple\nunpacks select the phase locals. The child receiver is read after the row slice\nloop, at the source evaluation point. Actual caller/capture frames derive its\noriginal identity; no desired restored state is an input.','Complete actual helper restoration with native row selections and child/interval\ncoverage derived. Ghost values are normalized without changing native execution.\nSaved dictionary protection through the child/interleave phases is derived from\noriginal ownership; no desired AFTER or SourceOuterMemory premise is supplied.')
b=old[start:];sig=b[:b.index(' := by')]
a=sig.index('    (childSelection :');z=sig.index('    {final : OwnedHeap}',a)
sig=sig[:a]+sig[z:]
sig=sig.replace('sourceUfDryCall_restoreHelper_observations','sourceUfDryCall_restoreHelper_normalizedRows')
body=b[b.index(' := by')+len(' := by'):b.index('    exact ⟨sourceUfDryCall_restoreLoop_dfsReferences')]
body=body.replace('have childRestore := SourceUfOldRowsRestoreRun.restore childSlices childDictionary','''have prefixFrames := sourceUfDryCall_restorePrefix_savedRowFrames '''+'storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun'+'''
    have capturedContents := sourceUfInsertionCapture_savedValues reads capture
    have childNormalized := sourceUfSavedRowsRestoreRun_normalized capturedContents.children
      capturedContents.dfs.children prefixFrames.1 prefixFrames.2.2.1 childSlices
    have childRestore := SourceUfOldRowsRestoreRun.restore childNormalized.1 childDictionary''')
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different'
base=args+' forestOwned reads items capture registration edge dfs dry prefixRun'
body+='''    have current := sourceUfDryCall_restorePrefix_storage '''+base+'''
    have prefixInputs := sourceUfDryCall_restorePrefix_savedInputs '''+base+'''
    have oldOwners := sourceUfCapture_childRowOwners storage reads capture childNormalized.2
    have currentOwners : ∀ row, row ∈ ufNormalizeSavedRows data.dfs.children childRows →
        prefixState.owners row.row = some (.childList row.key) :=
      fun row member => current.2.2 _ _ (oldOwners row member)
    have history := sourceUfInsertionCapture_history storage capture
    have targetOwner := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
    have childFrame := sourceUfOldRowsRestore_entryFrame current.2.1 currentOwners
      (by intro key token; simp) (current.2.2 _ _ targetOwner) (by intro token; simp) childRestore
    have interFrame := sourceUfInterleave_privateFrame childFrame.2.1 interleave
    have oldChild := childFrame.1 _ _ prefixInputs.1.intervalRowsOwned
    have savedChild := childFrame.1 _ _ prefixInputs.1.dfs.intervalsOwned
    have oldInter := interFrame _ _ (oldChild.2.trans prefixInputs.1.intervalRowsOwned)
    have savedInter := interFrame _ _ (savedChild.2.trans prefixInputs.1.dfs.intervalsOwned)
    have oldProtected := oldInter.1.trans (oldChild.1.trans prefixFrames.2.1)
    have savedProtected := savedInter.1.trans (savedChild.1.trans prefixFrames.2.2.2.1)
    have intervalNormalized := sourceUfOldRowsRestoreRun_normalized capturedContents.intervals
      capturedContents.dfs.intervals oldProtected savedProtected intervalRestore
    have childOrder : data.childOrder = data.dfs.childOrder :=
      (Object.dictionary.inj (Option.some.inj (reads.children.symm.trans reads.dfs.childrenData.typed))).2
    have intervalOrder : data.intervalOrder = data.dfs.intervalOrder :=
      (Object.dictionary.inj (Option.some.inj (reads.intervals.symm.trans reads.dfs.intervalData.typed))).2
    have childComplete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder := by
      intro key nonempty
      rw [childOrder]
      apply reads.dfs.childKeysComplete key
      intro absent
      apply nonempty
      have empty := (reads.dfs.childrenData.absent key).mpr absent
      simpa only [snapshotStoredEntries,reads.children] using empty
    have intervalComplete : ∀ key, data.intervalRefs key ≠ none → key ∈ data.intervalOrder := by
      intro key nonempty
      rw [intervalOrder]
      apply reads.dfs.intervalKeysComplete key
      intro absent
      apply nonempty
      have empty := (reads.dfs.intervalData.absent key).mpr absent
      simpa only [snapshotStoredEntries,reads.intervals] using empty
    have normalizedRun : SourceUfInsertionRestoreRun self saved.tuple
        (ufNormalizeSavedRows data.dfs.children childRows)
        (ufNormalizeSavedRows data.dfs.intervals intervalRows) dryAfter final :=
      .restore outerUnpack
        (by simp only [ufInsertionTupleValues,List.getElem?_cons_zero])
        (by simp only [ufInsertionTupleValues,List.getElem?_cons_zero,List.getElem?_cons_succ])
        (by simp only [ufInsertionTupleValues,List.getElem?_cons_zero,List.getElem?_cons_succ])
        (by simp only [ufInsertionTupleValues,List.getElem?_cons_zero,List.getElem?_cons_succ])
        (by simp only [ufInsertionTupleValues,List.getElem?_cons_zero,List.getElem?_cons_succ])
        (by simp only [ufInsertionTupleValues,List.getElem?_cons_zero,List.getElem?_cons_succ])
        innerUnpack prefixRun childNormalized.1 childField childDictionary interleave intervalNormalized.1
        reverseRestore forestRun loopRun
    exact sourceUfDryCall_restoreHelper_observations '''+args+''' lpOwned forestOwned reads items capture registration edge dfs dry
      childNormalized.2 intervalNormalized.2 childComplete intervalComplete forestComplete normalizedRun
'''
(f/'SourceUfHelperNormalizedRows.lean').write_text(pre+sig+' := by'+body+'\nend LNF.Reducible.DfsD3\n')
