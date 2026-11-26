from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');s=(f/'SourceUfFallbackForestReceiver.lean').read_text()
header=s[s.index('theorem sourceUfFallbackReject_restoreDfs_forestReceiver'):s.index(' :\n    outer[6]?')].replace('sourceUfFallbackReject_restoreDfs_forestReceiver','sourceUfFallbackReject_restoreForest_dfsFields')
header+='\n    {forestAfter : OwnedHeap}\n    (forestRun : SourceUfForestRestoreRun self outer afterReverse forestAfter)'
dry=(f/'SourceUfDryRejectWholeHelper.lean').read_text();start=dry.index('private theorem sourceUfDryRejectWholeSelected_restoreDfs_forestLinks_dfsFields');stop=dry.index('\nprivate theorem ',start+10);seq=dry[start:stop]
conclusion=seq[seq.index(' :\n    UfDfsAuxiliaryRestored'):seq.index(' := by')]
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup'
pre='  have dfsResult := sourceUfFallbackReject_restoreRows_dfsFields '+args+' prefixRun childRestore interleave intervalRestore reverseRestore\n'
pre+='  have receiver := sourceUfFallbackReject_restoreDfs_forestReceiver '+args+' outerUnpack prefixRun childRestore interleave intervalRestore reverseRestore\n'
pre+='  have memory := sourceUfFallbackReject_restoreRows_entryMemory '+args+' prefixRun childRestore interleave intervalRestore reverseRestore\n'
pre+='''  have registry := memory.1
  have history := sourceUfInsertionCapture_history storage capture
  have transport : ∀ address role, before.owners address = some role → afterReverse.owners address = some role :=
    fun address role owned => memory.2.2.1 address role (maintainedHistory_oldOwners storage history address role owned)
  obtain ⟨clock⟩ := storage.core.clock
  have intervalBefore : before.owners targets.intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
'''
body=seq[seq.index('  have forestAtEntry :='):].replace('after.heap','afterReverse.heap').replace('after.owners','afterReverse.owners')
(f/'SourceUfFallbackForestDfs.lean').write_text('''import LNF.Reducible.SourceUfFallbackDfsFields
import LNF.Reducible.SourceUfForestDfsFrames

/-! Preserve all restored native DFS observations through the actual forest/link
    block after failed fallback. Receiver and live ownership follow from original
    history and actual restoration, without assumed AFTER certificates. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+header+conclusion+' := by\n'+pre+body+'\nend LNF.Reducible.DfsD3\n')
