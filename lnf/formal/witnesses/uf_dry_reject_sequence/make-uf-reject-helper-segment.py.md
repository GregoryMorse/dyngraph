import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
old=(f/'SourceUfHelperNormalizedRows.lean').read_text()
private=old[old.index('private theorem '):old.index('theorem sourceUfDryCall_restoreHelper_normalizedRows')]
sig=old.split('theorem sourceUfDryCall_restoreHelper_normalizedRows',1)[1].split('    (forestComplete :',1)[0]
sig=sig.replace('probed dryAfter : OwnedHeap','probed dryAfter cleaned : OwnedHeap')
sig+='''    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
    ∃ prefixState childState interState rowState reverseState forestAfter,
      SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState ∧
      SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState ∧
      SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState ∧
      SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState ∧
      SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState reverseState ∧
      SourceUfForestRestoreRun self (ufInsertionTupleValues targets saved) reverseState forestAfter ∧
      SourceUfLoopRestoreRun self (ufInsertionTupleValues targets saved) forestAfter final ∧
      (UfDfsAuxiliaryRestored reverseState.heap targets.tree data.dfs ∧
        reverseState.heap targets.reverse = before.heap targets.reverse ∧
        reverseState.heap targets.children = before.heap targets.children ∧
        (∀ key address, data.childRefs key = some (.reference address) → reverseState.heap address = before.heap address) ∧
        reverseState.heap targets.intervals = before.heap targets.intervals ∧
        (∀ key address, data.intervalRefs key = some (.reference address) → reverseState.heap address = before.heap address)) := by
'''
body=old.split(' := by\n',3) # Extract actual helper body by unique inputs line.
start=old.index('  have inputs := sourceUfCaller_registrationDfsDryCall_savedInputs')
end=old.index('    have prefixFrames :=', start)
b=old[start:end]
b=b.replace('sourceUfCaller_registrationDfsDryCall_savedInputs','sourceUfCaller_dryRejectCleanup_savedInputs')
b=b.replace('capture registration edge dfs dry\n','capture registration edge dfs dry cleanup\n')
insert='''  obtain ⟨dryAttrs,dryOrder,dryTyped⟩ := ufReadAttribute_beforeType dryChild
  have cleanFrame := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ dryTyped (by trivial)
  have cleanChild : readAttribute cleaned.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,cleanFrame] using dryChild
'''
b=b.replace('  cases run with\n',insert+'  cases run with\n')
b=b.replace('prefixRun).trans dryChild','prefixRun).trans cleanChild')
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry cleanup prefixRun'
b+='''    have childRestore := SourceUfOldRowsRestoreRun.restore childSlices childDictionary
    refine ⟨prefixState,childState,interState,rowState,reverseState,forestAfter,
      prefixRun,childRestore,interleave,intervalRestore,reverseRestore,forestRun,loopRun,?_⟩
'''
b+='    exact sourceUfDryReject_restoreInterval_dfsFields '+args+' childRestore interleave intervalRestore reverseRestore\n'
header='''import LNF.Reducible.SourceUfDryRejectSequence

/-! Bind literal helper tuple locals and the post-slice child receiver after
    actual rejection cleanup. Retain the actual forest/loop suffix runs and
    derive the complete DFS segment observations before those suffixes. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''
(f/'SourceUfDryRejectHelperSegment.lean').write_text(header+private+'theorem sourceUfDryReject_restoreHelper_dfsSegment'+sig+b+'\nend LNF.Reducible.DfsD3\n')
