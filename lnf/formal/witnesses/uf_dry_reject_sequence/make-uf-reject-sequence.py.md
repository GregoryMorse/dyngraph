import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
old=(f/'SourceUfDryCallRestoreSequence.lean').read_text()
fields=(f/'SourceUfDryCallDfsFields.lean').read_text()
seq=old[old.index('theorem '):old.index('\nend LNF.')]
aux=fields[fields.index('theorem '):fields.index('\nend LNF.')]
s=seq+'\n'+aux
s=s.replace('SourceUfDryCall_restore', 'SourceUfDryRejectSelected_restore').replace('sourceUfDryCall_restore', 'sourceUfDryRejectSelected_restore')
for name in ['storage','savedInputs','savedRowFrames']:
 s=s.replace('sourceUfDryRejectSelected_restorePrefix_'+name,'sourceUfDryReject_restorePrefix_'+name)
s=s.replace('probed dryAfter prefixState : OwnedHeap','probed dryAfter cleaned prefixState : OwnedHeap')
s=s.replace('    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter prefixState)', '''    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState)''')
s=s.replace('dfs dry prefixRun','dfs dry cleanup prefixRun')
s=s.replace('sourceUfDryRejectSelected_restorePrefix_childrenRestore','sourceUfDryReject_restorePrefix_childrenNormalized')
s=s.replace('prefixRun childSelection childComplete childRestore','prefixRun childRestore')
s=s.replace('have childResult := And.intro childFull.1 childFull.2.2','have childResult := childFull')
s=s.replace('theorem sourceUfDryRejectSelected_', 'private theorem sourceUfDryRejectSelected_')
# Public wrapper removes all selected-row and completeness premises. It uses
# actual native runs on the same heaps, normalizing only unused ghost values.
t=s.split('private theorem sourceUfDryRejectSelected_restoreRows_dfsFields',1)[1].split(' := by',1)[0]
a=t.index('    (childSelection :'); b=t.index('    (childRestore :',a)
t=t[:a]+t[b:]
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun'
wrapper='theorem sourceUfDryReject_restoreInterval_dfsFields'+t+' := by\n'
wrapper+='  have frames := sourceUfDryReject_restorePrefix_savedRowFrames '+args+'\n'
wrapper+='  have intervalNormalized := sourceUfDryReject_interleave_intervalNormalization '+args+' childRestore interleave intervalRestore\n'
wrapper+='''  have contents := sourceUfInsertionCapture_savedValues reads capture
  have childNormalized := sourceUfOldRowsRestoreRun_normalized contents.children contents.dfs.children
    frames.1 frames.2.2.1 childRestore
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
'''
wrapper+='  exact sourceUfDryRejectSelected_restoreRows_dfsFields '+args+' childNormalized.2 intervalNormalized.2 childComplete intervalComplete childNormalized.1 interleave intervalNormalized.1 reverseRestore\n'
header='''import LNF.Reducible.SourceUfDryRejectChildEntry

/-! Source-ordered interval/reverse restoration after actual rejection cleanup.
    The public result derives saved-row selection and complete key coverage;
    no desired AFTER contents or SourceOuterMemory premise is used. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''
(f/'SourceUfDryRejectSequence.lean').write_text(header+s+'\n'+wrapper+'\nend LNF.Reducible.DfsD3\n')
