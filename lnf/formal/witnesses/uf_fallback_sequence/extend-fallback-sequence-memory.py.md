from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');p=f/'SourceUfFallbackSequenceMemory.lean';s=p.read_text()
s=s.replace('  have savedMemory := ufInsertionSavedMemory_privateFrame childMemory.2.1 suffixFrame','''  have savedMemory : UfInsertionSavedMemory afterReverse saved :=
    ⟨snapshotSavedMemory_privateFrame childMemory.2.1.dfs suffixFrame,
      (suffixFrame _ _ childMemory.2.1.childRowsOwned).2.trans childMemory.2.1.childRowsOwned,
      (suffixFrame _ _ childMemory.2.1.intervalRowsOwned).2.trans childMemory.2.1.intervalRowsOwned⟩''')
header=s[s.index('theorem '):s.index(' :\n    TreeFieldRegistry')].replace('sourceUfFallbackReject_restoreRows_entryMemory','sourceUfFallbackReject_restoreDfs_forestInputs')
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different'
body=''' :
    afterReverse.heap saved.forestValues = some (.dictionary data.forest data.forestOrder) ∧
    afterReverse.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents afterReverse.heap links ∧
    afterReverse.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    UfInsertionOuterSavedMemory afterReverse saved links := by
  have memory := sourceUfFallbackReject_restoreRows_entryMemory ARGS lpOwned forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun childRestore interleave intervalRestore reverseRestore
  have inputs := sourceUfFallbackReject_restorePrefix_savedInputs ARGS forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun
  have frame := memory.2.2.2
  have prefixMemory := inputs.2.1
  refine ⟨(frame _ 30 prefixMemory.forest).1.trans inputs.2.2.1.forest,
    (frame _ 90 prefixMemory.linksOwned).1.trans inputs.2.2.2.2.2.1,?_,
    (frame _ 92 prefixMemory.tuple).1.trans inputs.2.2.2.2.1,
    ufInsertionOuterSavedMemory_privateFrame prefixMemory frame⟩
  intro link member
  exact (frame _ 91 (prefixMemory.rows link member)).1.trans (inputs.2.2.2.2.2.2.1 link member)
'''.replace('ARGS',args)
s=s.replace('\nend LNF.Reducible.DfsD3\n','\n'+header+body+'\nend LNF.Reducible.DfsD3\n');p.write_text(s)
