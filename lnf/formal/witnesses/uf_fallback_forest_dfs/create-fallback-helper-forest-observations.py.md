from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');s=(f/'SourceUfFallbackHelperForest.lean').read_text()
s=s.replace('import LNF.Reducible.SourceUfFallbackForestLinks','import LNF.Reducible.SourceUfFallbackForestDfs')
s=s.replace('Bind original forest and item parent/rank restoration','Bind original DFS, forest and item parent/rank restoration')
s=s.replace('sourceUfFallbackReject_restoreHelper_forestLinks','sourceUfFallbackReject_restoreHelper_forestObservations')
a=s.index('      forestAfter.heap targets.forest');b=s.index(' := by',a)
old=s[a:b]
obs='''      (UfDfsAuxiliaryRestored forestAfter.heap targets.tree data.dfs ∧
       forestAfter.heap targets.reverse = before.heap targets.reverse ∧
       forestAfter.heap targets.children = before.heap targets.children ∧
       (∀ key address, data.childRefs key = some (.reference address) → forestAfter.heap address = before.heap address) ∧
       forestAfter.heap targets.intervals = before.heap targets.intervals ∧
       (∀ key address, data.intervalRefs key = some (.reference address) → forestAfter.heap address = before.heap address)) ∧
      ('''+old.strip()+')'
s=s[:a]+obs+s[b:]
needle='    exact ⟨_,_,_,_,_,_,prefixRun,block,interleave,intervalRestore,reverseRestore,'
s=s.replace(needle,'    have dfsRestored := sourceUfFallbackReject_restoreForest_dfsFields storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup outerUnpack prefixRun block interleave intervalRestore reverseRestore forestRun\n'+needle)
s=s.replace('loopRun,restored⟩','loopRun,dfsRestored,restored⟩')
(f/'SourceUfFallbackHelperForestObservations.lean').write_text(s)
