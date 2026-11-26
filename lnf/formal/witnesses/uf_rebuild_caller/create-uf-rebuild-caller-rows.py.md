from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceUfRebuildRegistrationRestore.lean').read_text()
common=s[s.index('    (storage : CallerGraphStorage',s.index('theorem sourceUfRebuild_registrationOperations_restoreForest')):s.index('    (operations : SourceUfOperationsRun registered changed)',s.index('theorem sourceUfRebuild_registrationOperations_restoreForest'))]
common=common.replace('{dfs : DfsSnapshotPayload}', '{initialDfs : DfsSnapshotPayload}').replace('targets.reverse dfs)', 'targets.reverse initialDfs)')
body=s[s.index('  have caller :=',s.index('theorem sourceUfRebuild_registrationOperations_restoreForest')):s.index('  have result :=',s.index('theorem sourceUfRebuild_registrationOperations_restoreForest'))]
# Caller rows need live items, but no complete-order premise.
body=body[:body.index('  have dataComplete')]+body[body.index('  have dataItems'):]
modules=[]
for reject in [False,True]:
 oldName='sourceUfDryReject_restorePrefix_rowsDomain' if reject else 'sourceUfDryCall_restorePrefix_rowsDomain'
 old=(f/('SourceUfDryRejectRows.lean' if reject else 'SourceUfDryCallRestoreRows.lean')).read_text()
 start=old.index('theorem '+oldName);end=old.index(' := by',start)
 statement=old[start:end]
 edgeStart=statement.index('    (edge :')
 returnStart=statement.index(' :\n    (∀ rows',edgeStart)
 phases=statement[edgeStart:returnStart]
 conclusion=statement[returnStart:]
 conclusion=conclusion.replace('before.heap rows','rebuilt.heap rows').replace('data.dfs.', 'initialDfs.')
 newName='sourceUfRebuild_rejectCleanupRestorePrefix_rowsDomain' if reject else 'sourceUfRebuild_dryRestorePrefix_rowsDomain'
 header='theorem '+newName+''' {before swept rebuilt captured registered inserted probed dryAfter after : OwnedHeap}
    {self successors predecessors token tuple counter : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {initialDfs : DfsSnapshotPayload} {x y : Int}
'''
 if reject:header=header.replace('dryAfter after : OwnedHeap','dryAfter cleaned after : OwnedHeap')
 b=body+'''  have result := '''+oldName+'''
    ⟨caller.1.core,caller.1.successors⟩ caller.1.predecessors owners.2.1 owners.2.2.1 caller.2.1
    allowed allowed zeroExcluded zeroExcluded excluded notGraph notSet lpTyped different owners.2.2.2.2
    reads dataItems capture registration edge dfs dry '''+('cleanup ' if reject else '')+'''prefixRun
  simpa only [same] using result
'''
 modules.append(header+common+phases+conclusion+' := by\n'+b)
(f/'SourceUfRebuildCallerRows.lean').write_text('''import LNF.Reducible.SourceUfRebuildRegistrationRestore
import LNF.Reducible.SourceUfDryCallRestoreRows
import LNF.Reducible.SourceUfDryRejectRows

/-! Derive native caller row-domain inputs from actual normal rebuild, then
    compose registration, edge insertion, DFS, dry run and restore prefix.
    Rejection additionally follows actual graph cleanup. Fixed-vertex updates. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+ '\n'.join(modules)+'\nend LNF.Reducible.DfsD3\n')
