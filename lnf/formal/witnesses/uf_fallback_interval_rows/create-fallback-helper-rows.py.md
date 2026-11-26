from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');prior=(f/'SourceUfFallbackChildReceiver.lean').read_text();a=prior.index('theorem sourceUfFallbackReject_restoreHelper_childBlock');b=prior.index('\n    {final :',a)
header=prior[a:b].replace('sourceUfFallbackReject_restoreHelper_childBlock','sourceUfFallbackReject_restoreHelper_twoRows')
private=prior[prior.index('private theorem snapshotTupleValues_injective'):prior.index('private theorem capture_childReceiver')]
proof=prior[prior.index('  have inputs :=',b):prior.index('\nend LNF.Reducible.DfsD3',b)]
a=proof.index('    have restored :=');proof=proof[:a]+'''    have restored := sourceUfFallbackReject_restoreInterval_originalRows storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun block interleave intervalRestore
    exact ⟨_,_,_,_,prefixRun,block,interleave,intervalRestore,restored⟩
'''
s='''import LNF.Reducible.SourceUfFallbackIntervalRows

/-! Bind the restored child/interval segment to actual full-helper tuple
    decoding and native child-field evaluation. The endpoint precedes reverse,
    forest/link and loop restoration; final helper observations remain open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+private+header+'''
    {final : OwnedHeap} {childRows intervalRows : List UfSavedRow}
    (run : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned final) :
    ∃ prefixState childState interState rowState,
      SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState ∧
      SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState ∧
      SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState ∧
      SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState ∧
      rowState.heap targets.children = before.heap targets.children ∧
      (∀ key address, data.childRefs key = some (.reference address) → rowState.heap address = before.heap address) ∧
      rowState.heap targets.intervals = before.heap targets.intervals ∧
      (∀ key address, data.intervalRefs key = some (.reference address) → rowState.heap address = before.heap address) := by
'''+proof+'\nend LNF.Reducible.DfsD3\n'
(f/'SourceUfFallbackHelperRows.lean').write_text(s)
