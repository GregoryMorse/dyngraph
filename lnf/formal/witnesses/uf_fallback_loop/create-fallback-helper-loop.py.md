from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');s=(f/'SourceUfFallbackHelperForestObservations.lean').read_text()
s=s.replace('import LNF.Reducible.SourceUfFallbackForestDfs','import LNF.Reducible.SourceUfFallbackLoopForest')
s=s.replace('sourceUfFallbackReject_restoreHelper_forestObservations','sourceUfFallbackReject_restoreHelper_loopObservations')
a=s.index('    ∃ prefixState childState');b=s.index(' := by',a)
d=(f/'SourceUfFallbackLoopForest.lean').read_text();c=d[d.index(' :\n    (UfDfsAuxiliaryRestored')+3:d.index(' := by')]
t=(f/'SourceUfFallbackLoopState.lean').read_text();state=t[t.index(' :\n    final.heap')+3:t.index(' := by')]
s=s[:a]+'    ('+c.strip()+') ∧\n    ('+state.strip()+')'+s[b:]
a=s.index('    have restored :=');s=s[:a]+'''    have restored := sourceUfFallbackReject_restoreLoop_dfsForestFields storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup outerUnpack prefixRun block interleave intervalRestore reverseRestore forestRun loopRun forestComplete
    have loopState := sourceUfFallbackReject_restoreLoop_state storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup outerUnpack prefixRun block interleave intervalRestore reverseRestore forestRun loopRun
    exact ⟨restored,loopState⟩

end LNF.Reducible.DfsD3
'''
s=s.replace('Bind original DFS, forest and item parent/rank restoration','Bind final DFS, forest, item parent/rank and loop state restoration')
s=s.replace('helper. The endpoint precedes loop restoration; final rollback remains open.', 'helper FINAL state. Caller DFS references and reject counter/return remain open.')
(f/'SourceUfFallbackHelperLoopObservations.lean').write_text(s)
