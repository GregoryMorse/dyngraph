from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');s=(f/'SourceUfFallbackForestReceiver.lean').read_text()
header=s[s.index('theorem sourceUfFallbackReject_restoreDfs_forestReceiver'):s.index(' :\n    outer[6]?')].replace('sourceUfFallbackReject_restoreDfs_forestReceiver','sourceUfFallbackReject_restoreDfs_forestLinks')
header+='''
    {forestAfter : OwnedHeap}
    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    (forestRun : SourceUfForestRestoreRun self outer afterReverse forestAfter)'''
dry=(f/'SourceUfDryRejectWholeHelper.lean').read_text();seq=dry[dry.index('private theorem sourceUfDryRejectWholeSelected_restoreDfs_forestLinks'):dry.index('\nprivate theorem ',dry.index('private theorem sourceUfDryRejectWholeSelected_restoreDfs_forestLinks')+10)]
# finite forest/link proof uses native restore lemmas, unchanged.
conclusion=seq[seq.index(' :\n    forestAfter.heap'):seq.index(' := by')]
body=seq[seq.index('  have linkData :='):]
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup'
pre='  have inputs := sourceUfFallbackReject_restoreDfs_forestInputs '+args+' prefixRun childRestore interleave intervalRestore reverseRestore\n'
pre+='  have receiver := sourceUfFallbackReject_restoreDfs_forestReceiver '+args+' outerUnpack prefixRun childRestore interleave intervalRestore reverseRestore\n'
(f/'SourceUfFallbackForestLinks.lean').write_text('''import LNF.Reducible.SourceUfFallbackForestReceiver

/-! Exact original forest dictionary and UF item parent/rank restoration after
    actual failed-fallback forest/link block. BEFORE key-order completeness is
    explicit; no final-helper or later-loop preservation is asserted. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+header+conclusion+' := by\n'+pre+body+'\nend LNF.Reducible.DfsD3\n')
