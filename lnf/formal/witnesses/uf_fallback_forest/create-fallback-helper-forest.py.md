from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');s=(f/'SourceUfFallbackHelperSequence.lean').read_text()
s=s.replace('import LNF.Reducible.SourceUfFallbackRestoreSequence','import LNF.Reducible.SourceUfFallbackForestLinks')
s=s.replace('/-! Bind the restored reverse/child/interval segment to actual full-helper tuple\n    decoding and native child-field evaluation. The endpoint follows reverse and precedes\n    forest/link and loop restoration; final helper observations remain open. -/','/-! Bind original forest and item parent/rank restoration to the actual full\n    helper. The endpoint precedes loop restoration; final rollback remains open. -/')
s=s.replace('sourceUfFallbackReject_restoreHelper_sequence','sourceUfFallbackReject_restoreHelper_forestLinks')
s=s.replace('    (run : SourceUfInsertionRestoreRun','    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)\n    (run : SourceUfInsertionRestoreRun')
a=s.index(' :\n    ∃ prefixState');b=s.index(' := by',a)
s=s[:a]+''' :
    ∃ prefixState childState interState rowState reverseState forestAfter,
      SourceUfInsertionRestorePrefixRun self saved.tuple cleaned prefixState ∧
      SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState ∧
      SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState ∧
      SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState ∧
      SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState reverseState ∧
      SourceUfForestRestoreRun self (ufInsertionTupleValues targets saved) reverseState forestAfter ∧
      SourceUfLoopRestoreRun self (ufInsertionTupleValues targets saved) forestAfter final ∧
      forestAfter.heap targets.forest = before.heap targets.forest ∧
      readAttribute forestAfter.heap (.reference self) "lp" = some (.reference targets.lp) ∧
      (∀ key item, data.forest key = some (.reference item) →
        sourceOfflineDsuParent forestAfter.heap item = sourceOfflineDsuParent before.heap item ∧
        sourceOfflineDsuRank forestAfter.heap item = sourceOfflineDsuRank before.heap item)'''+s[b:]
s=s.replace('have restored := sourceUfFallbackReject_restoreRows_sequence','have restored := sourceUfFallbackReject_restoreDfs_forestLinks')
s=s.replace('fallback cleanup prefixRun block interleave intervalRestore reverseRestore\n    exact','fallback cleanup outerUnpack prefixRun block interleave intervalRestore reverseRestore forestComplete forestRun\n    exact')
s=s.replace('⟨_,_,_,_,_,prefixRun,block,interleave,intervalRestore,reverseRestore,restored⟩','⟨_,_,_,_,_,_,prefixRun,block,interleave,intervalRestore,reverseRestore,\n      forestRun,\n      loopRun,restored⟩')
(f/'SourceUfFallbackHelperForest.lean').write_text(s)
