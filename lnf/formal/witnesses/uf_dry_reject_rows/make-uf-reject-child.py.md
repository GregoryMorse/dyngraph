import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
old=(f/'SourceUfDryCallRestoreRows.lean').read_text()
t=old.split('theorem sourceUfDryCall_restorePrefix_childrenRestore',1)[1].split(' := by',1)[0]
t=t.replace('probed dryAfter after : OwnedHeap','probed dryAfter cleaned after : OwnedHeap')
t=t.replace('    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter after)', '''    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after)''')
a=t.index('    (selection :');b=t.index('    (restore :',a);t=t[:a]+t[b:]
t=t.replace('    (∀ row, row ∈ rows → restored.heap row.row = before.heap row.row) ∧\n','')
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun'
s='theorem sourceUfDryReject_restorePrefix_childrenNormalized'+t+' := by\n'
s+='  have frames := sourceUfDryReject_restorePrefix_savedRowFrames '+args+'\n'
s+='  have domains := sourceUfDryReject_restorePrefix_rowsDomain '+args+'\n'
s+='''  have contents := sourceUfInsertionCapture_savedValues reads capture
  have normalized := sourceUfOldRowsRestoreRun_normalized contents.children contents.dfs.children
    frames.1 frames.2.2.1 restore
  have domain := domains.1 (ufNormalizeSavedRows data.dfs.children rows) normalized.2
  have childOrder : data.childOrder = data.dfs.childOrder :=
    (Object.dictionary.inj (Option.some.inj (reads.children.symm.trans reads.dfs.childrenData.typed))).2
  have complete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder := by
    intro key nonempty
    rw [childOrder]
    apply reads.dfs.childKeysComplete key
    intro absent
    apply nonempty
    have empty := (reads.dfs.childrenData.absent key).mpr absent
    simpa only [snapshotStoredEntries,reads.children] using empty
  obtain ⟨entries,order,typed⟩ := frames.2.2.2.2.2.2.1
  have restoredRows := sourceUfInsertionRestore_oldRows (frames.1.trans contents.children) typed
    (sourceUfInsertionCapture_rowDictionariesSeparate reads capture).1 complete
    domain.1 domain.2.2 domain.2.1 normalized.1
  exact ⟨restoredRows.1.trans reads.children.symm,restoredRows.2.2⟩
'''
p=f/'SourceUfDryRejectRows.lean';raw=p.read_text();raw=raw.replace('\nend LNF.Reducible.DfsD3\n','\n'+s+'\nend LNF.Reducible.DfsD3\n');p.write_text(raw)
