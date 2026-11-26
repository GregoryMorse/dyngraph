from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceUfFallbackHelperRows.lean').read_text().replace('import LNF.Reducible.SourceUfFallbackIntervalRows','import LNF.Reducible.SourceUfFallbackRestoreSequence')
s=s.replace('Bind the restored child/interval segment','Bind the restored reverse/child/interval segment').replace('The endpoint precedes reverse,','The endpoint follows reverse and precedes')
s=s.replace('sourceUfFallbackReject_restoreHelper_twoRows','sourceUfFallbackReject_restoreHelper_sequence')
s=s.replace('∃ prefixState childState interState rowState,','∃ prefixState childState interState rowState reverseState,')
needle='      rowState.heap targets.children = before.heap targets.children ∧'
s=s.replace(needle,'      SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState reverseState ∧\n      reverseState.heap targets.reverse = before.heap targets.reverse ∧\n'+needle)
# Only conclusion heap observations become reverse endpoint.
a=s.index('      reverseState.heap targets.reverse');b=s.index(' := by',a)
s=s[:a]+s[a:b].replace('rowState.heap','reverseState.heap')+s[b:]
s=s.replace('have restored := sourceUfFallbackReject_restoreInterval_originalRows','have restored := sourceUfFallbackReject_restoreRows_sequence')
s=s.replace('prefixRun block interleave intervalRestore\n    exact','prefixRun block interleave intervalRestore reverseRestore\n    exact')
s=s.replace('⟨_,_,_,_,prefixRun,block,interleave,intervalRestore,restored⟩','⟨_,_,_,_,_,prefixRun,block,interleave,intervalRestore,reverseRestore,restored⟩')
(f/'SourceUfFallbackHelperSequence.lean').write_text(s)
