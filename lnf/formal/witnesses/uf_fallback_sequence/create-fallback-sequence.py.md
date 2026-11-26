from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceUfFallbackIntervalRows.lean').read_text()
header=s[s.index('theorem '):s.index(' :\n    restored.heap targets.children')]
header=header.replace('sourceUfFallbackReject_restoreInterval_originalRows','sourceUfFallbackReject_restoreRows_sequence')
header += '\n    {afterReverse : OwnedHeap}\n    (reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse restored afterReverse)'
dry=(f/'SourceUfDryRejectWholeHelper.lean').read_text()
seq=dry[dry.index('private theorem sourceUfDryRejectWholeSelected_restoreRows_sequence'):dry.index('private theorem sourceUfDryRejectWholeSelected_restoreChild_auxiliaryInputs')]
conclusion=seq[seq.index(' :\n    after.heap targets.reverse'):seq.index(' := by')].replace('after.heap','afterReverse.heap')
pre=s[s.index('  have contents :='):s.index('  have intervalArraysOwned')]
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun childRestore interleave intervalRestore'
pre='  have rowsResult := sourceUfFallbackReject_restoreInterval_originalRows '+args+'\n'+pre
body=seq[seq.index('  have history :='):]
a=body.index('  have childOwnersCaptured :=');b=body.index('  have interFrame :=')
body=body[:a]+'''  have childTargetCaptured := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
'''+body[b:]
body=body.replace('intervalRows','(ufNormalizeSavedRows data.dfs.intervals intervalRows)')
body=body.replace('rowState','restored')
body=body.replace('  have reverseProtectedChild := (childFrame.1 _ _ inputs.1.dfs.reverseOwned).1','  have reverseProtectedChild := (childMemory.2.2.2.1 _ _ inputs.1.dfs.reverseOwned).1')
body=body.replace('intervalTarget (by intro token; simp) intervalRestore','intervalTarget (by intro token; simp) intervalNormalized.1')
(f/'SourceUfFallbackRestoreSequence.lean').write_text('''import LNF.Reducible.SourceUfFallbackHelperRows

/-! Exact original reverse dictionary and child/interval dictionaries and arrays
    through actual failed-fallback restore sequence. No AFTER observations are
    assumed; forest/link/loop suffix preservation remains separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+header+conclusion+' := by\n'+pre+body+'\nend LNF.Reducible.DfsD3\n')
