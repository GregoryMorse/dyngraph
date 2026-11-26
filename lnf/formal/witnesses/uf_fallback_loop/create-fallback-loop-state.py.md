from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceUfFallbackLoopInputs.lean').read_text()
header=s[s.index('theorem '):s.index(' :\n    forestAfter.heap')].replace('sourceUfFallbackReject_restoreForest_loopInputs','sourceUfFallbackReject_restoreLoop_state')
header+='\n    {final : OwnedHeap}\n    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final)'
d=(f/'SourceUfDryRejectWholeHelper.lean').read_text();a=d.index('private theorem sourceUfDryRejectWholeSelected_restoreLoop_state');b=d.index('\nprivate theorem ',a+20);d=d[a:b]
conclusion=d[d.index(' :\n    final.heap'):d.index(' := by')]
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different'
body='  have inputs := sourceUfFallbackReject_restoreForest_loopInputs '+args+' lpOwned forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup outerUnpack prefixRun childRestore interleave intervalRestore reverseRestore forestRun\n'
body+=d[d.index('  have fresh :='):]
a=body.index('  have savedInputs :=');b=body.index('\n  have outerValues',a)
body=body[:a]+'  have savedInputs := sourceUfCaller_actualFallbackReject_savedInputs '+args+' forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup'+body[b:]
# Derive tuple equality directly from the already established actual prefix inputs.
a=body.index('  have savedInputs :=');b=body.index('\n  have outerValues',a)
body=body[:a]+'  have savedInputs := sourceUfCaller_registrationDfsFallbackReject_savedInputs '+args+' forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup'+body[b:]
# outer unpack occurs before prefix; use cleanup inputs instead, locate existing source theorem below.
(f/'SourceUfFallbackLoopState.lean').write_text('''import LNF.Reducible.SourceUfFallbackLoopInputs
import LNF.Reducible.SourceUfLoopDictionaries
import LNF.Reducible.SourceUfLoopCounts
import LNF.Reducible.SourceUfLoopReferences

/-! Actual fallback loop restoration from derived native saved inputs.
No desired AFTER contents, ownership or frame assumptions. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+header+conclusion+' := by\n'+body+'\nend LNF.Reducible.DfsD3\n')
