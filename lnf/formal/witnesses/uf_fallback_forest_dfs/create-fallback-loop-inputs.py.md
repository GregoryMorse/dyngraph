from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');s=(f/'SourceUfFallbackForestDfs.lean').read_text()
header=s[s.index('theorem sourceUfFallbackReject_restoreForest_dfsFields'):s.index(' :\n    UfDfsAuxiliaryRestored')].replace('sourceUfFallbackReject_restoreForest_dfsFields','sourceUfFallbackReject_restoreForest_loopInputs')
dry=(f/'SourceUfDryRejectWholeHelper.lean').read_text();start=dry.index('private theorem sourceUfDryRejectWholeSelected_restoreForest_loopInputs');stop=dry.index('\nprivate theorem ',start+10);seq=dry[start:stop]
conclusion=seq[seq.index(' :\n    forestAfter.heap'):seq.index(' := by')]
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different'
pre='  have inputs := sourceUfFallbackReject_restorePrefix_savedInputs '+args+' forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun\n'
pre+='  have endpoint := sourceUfFallbackReject_restoreRows_entryMemory '+args+' lpOwned forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun childRestore interleave intervalRestore reverseRestore\n'
body=seq[seq.index('  have prefixMemory :='):]
body=body.replace('tail.1','endpoint.2.2.2').replace('tail.2','endpoint.2.2.1')
a=body.index('  have receiver :=');b=body.index('\n  cases forestRun',a)
body=body[:a]+'  have receiver := sourceUfFallbackReject_restoreDfs_forestReceiver '+args+' lpOwned forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup outerUnpack prefixRun childRestore interleave intervalRestore reverseRestore'+body[b:]
(f/'SourceUfFallbackLoopInputs.lean').write_text('''import LNF.Reducible.SourceUfFallbackHelperForestObservations
import LNF.Reducible.SourceUfForestOuterMemory

/-! Derive saved parent/type/count/tuple contents and outer saved ownership
    after actual failed-fallback forest/link restoration. These are native inputs
    to the remaining loop restore; no desired AFTER premise is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+header+conclusion+' := by\n'+pre+body+'\nend LNF.Reducible.DfsD3\n')
