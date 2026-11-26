from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
caller=(f/'SourceUfRebuildCallerRows.lean').read_text()
old=(f/'SourceUfDryRejectRows.lean').read_text()
normal=old[old.index('  have frames :=',old.index('theorem sourceUfDryReject_restorePrefix_childrenNormalized')):old.index('\nend LNF.Reducible.DfsD3')]
modules=[]
for reject in [False,True]:
 sourceName='sourceUfRebuild_rejectCleanupRestorePrefix_rowsDomain' if reject else 'sourceUfRebuild_dryRestorePrefix_rowsDomain'
 start=caller.index('theorem '+sourceName);sigEnd=caller.index(' :\n    (∀ rows',start)
 header=caller[start:sigEnd]
 bodyStart=caller.index(' := by',sigEnd)+len(' := by\n');bodyEnd=caller.index('  have result :=',bodyStart)
 derive=caller[bodyStart:bodyEnd]
 for interval in [False,True]:
  field='intervals' if interval else 'children';savedField='intervalRows' if interval else 'childRows'
  newName=sourceName.replace('rowsDomain',field+'Normalized')
  signature=header.replace(sourceName,newName)+'''
    {rows : List UfSavedRow} {restored : OwnedHeap}
    (restore : SourceUfOldRowsRestoreRun targets.'''+field+' saved.'+savedField+' saved.dfs.'+field+''' rows after restored) :
    restored.heap targets.'''+field+' = rebuilt.heap targets.'+field+''' ∧
      (∀ key address, readSubscript rebuilt.heap (.reference targets.'''+field+''') (.integer key) = some (.reference address) →
        restored.heap address = rebuilt.heap address) := by
'''
  # Instantiate the existing rejection normalization proof at the derived rebuild boundary.
  proof=normal.replace('storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items',
    '⟨caller.1.core,caller.1.successors⟩ caller.1.predecessors owners.2.1 owners.2.2.1 caller.2.1 allowed allowed zeroExcluded zeroExcluded excluded notGraph notSet lpTyped different owners.2.2.2.2 reads dataItems')
  if not reject:proof=proof.replace('sourceUfDryReject_restorePrefix','sourceUfDryCall_restorePrefix').replace('dry cleanup prefixRun','dry prefixRun')
  if interval:
   proof=proof.replace('contents.children','contents.intervals').replace('contents.dfs.children','contents.dfs.intervals').replace('data.dfs.children','data.dfs.intervals').replace('data.childOrder','data.intervalOrder').replace('data.dfs.childOrder','data.dfs.intervalOrder').replace('data.childRefs','data.intervalRefs').replace('reads.children','reads.intervals').replace('reads.dfs.childrenData','reads.dfs.intervalData').replace('reads.dfs.childOrder','reads.dfs.intervalOrder').replace('reads.dfs.childKeysComplete','reads.dfs.intervalKeysComplete').replace('reads.dfs.children','reads.dfs.intervals')
   proof=proof.replace('frames.1 frames.2.2.1 restore','frames.2.1 frames.2.2.2.1 restore').replace('domains.1 (ufNormalizeSavedRows','domains.2 (ufNormalizeSavedRows').replace('frames.2.2.2.2.2.2.1','frames.2.2.2.2.2.2.2').replace('(frames.1.trans contents.intervals)','(frames.2.1.trans contents.intervals)').replace('rowDictionariesSeparate reads capture).1','rowDictionariesSeparate reads capture).2')
  original='  exact ⟨restoredRows.1.trans reads.'+field+'.symm,restoredRows.2.2⟩'
  proof=proof.replace(original,'''  refine ⟨restoredRows.1.trans reads.'''+field+'''.symm,?_⟩
  intro key address lookup
  exact restoredRows.2.2 key address (by simpa only [readSubscript,reads.'''+field+'''] using lookup)''')
  modules.append(signature+derive+proof+'\n')
(f/'SourceUfRebuildNormalizedRows.lean').write_text('''import LNF.Reducible.SourceUfRebuildCallerRows

/-! Actual rebuild/capture discharges all native payload and owner inputs.
    Actual old-row restore enumerations are normalized to captured DFS values;
    no row selection or order completeness certificate is assumed. Each root
    covers the named row restore immediately after the actual restore prefix.
    Transport through the full caller restore chronology remains separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+ '\n'.join(modules)+'\nend LNF.Reducible.DfsD3\n')
