from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceUfRestorePairedRollback.lean').read_text();start=s.index('theorem sourceUfReject_restoreHelper_pairedRollback');a=s.index('    final.heap successors',start);b=s.index(' := by\n',a)
header=s[start:a].replace('sourceUfReject_restoreHelper_pairedRollback','sourceUfReject_restoreHelper_snapshotObservations')
header=header.replace('    (run : SourceUfInsertionRestoreRun','    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)\n    (run : SourceUfInsertionRestoreRun')
graph=s[a:b].strip()
snap=(f/'SourceUfDryRejectWholeHelper.lean').read_text();a=snap.index('    (readAttribute final.heap',snap.index('theorem sourceUfDryReject_restoreHelper_observations'));b=snap.index(' := by\n',a);observations=snap[a:b].strip()
body=''' := by
  have graph := sourceUfReject_restoreHelper_pairedRollback storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items xRead yRead predRead succRow predRow preamble edge dfs dry cleanup lpOwned run
  cases preamble with
  | preamble capture successor predecessor registration =>
    have snapshot := sourceUfDryReject_restoreHelper_observations storage predRegistry parentOwned typeOwned
      selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped
      different lpOwned forestOwned reads items capture registration edge dfs dry cleanup forestComplete run
    exact ⟨graph,snapshot⟩
'''
Path('/tmp/SourceUfSnapshotObservations.lean').write_text('import LNF.Reducible.SourceUfRestorePairedRollback\n\n/-! Combine graph rollback with the existing DFS, loop/scheduler and UF\nforest/link restoration observations in their exact original source domain.\nNormal phase executions and original forest key coverage remain explicit. -/\nset_option autoImplicit false\nnamespace LNF.Reducible.DfsD3\n\n'+header+'    ('+graph+') ∧\n    ('+observations+')'+body+'\nend LNF.Reducible.DfsD3\n')
