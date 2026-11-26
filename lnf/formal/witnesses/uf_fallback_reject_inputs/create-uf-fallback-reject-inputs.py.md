import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceUfFallbackSavedInputs.lean').read_text()
a=s.index('theorem sourceUfFallbackFailure_savedInputs');b=s.index('\ntheorem sourceUfFallbackCounter_savedInputs',a)
generic=s[a:b]
head=generic[:generic.index(' := by')]
head=head.replace('sourceUfFallbackFailure_savedInputs','sourceUfFallbackReject_savedInputs')
head=head.replace('{before after : OwnedHeap}','{before failed after : OwnedHeap}')
head=head.replace('none before after) :','none before failed)\n    {x y : Int} {hadSucc hadPred : Bool}\n    (cleanup : SourceUfRejectGraphCleanupRun graph pred x y hadSucc hadPred failed after) :')
assert 'failed after) :' in head
body=''' := by
  have inputs := sourceUfFallbackFailure_savedInputs live registry callerOwned memory outer contents
    tupleOwner tuple list rows run
  exact sourceUfRejectGraphCleanup_nativeSavedInputs inputs.1 inputs.2.1 inputs.2.2.1 inputs.2.2.2.1
    inputs.2.2.2.2.1 inputs.2.2.2.2.2.1 inputs.2.2.2.2.2.2 cleanup
'''
s=(f/'SourceUfCallerFallbackInputs.lean').read_text();a=s.index('theorem sourceUfCaller_registrationDfsFallback_savedInputs');head2=s[a:s.index(' := by',a)]
head2=head2.replace('sourceUfCaller_registrationDfsFallback_savedInputs','sourceUfCaller_registrationDfsFallbackReject_savedInputs').replace('probed entered after : OwnedHeap','probed entered failed after : OwnedHeap')
head2=head2.replace('none entered after) :','none entered failed)\n    {hadSucc hadPred : Bool}\n    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed after) :')
assert 'failed after) :' in head2
body2=''' := by
  have inputs := sourceUfCaller_registrationDfsFallback_savedInputs storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback
  exact sourceUfRejectGraphCleanup_nativeSavedInputs inputs.1 inputs.2.1 inputs.2.2.1 inputs.2.2.2.1
    inputs.2.2.2.2.1 inputs.2.2.2.2.2.1 inputs.2.2.2.2.2.2 cleanup
'''
(f/'SourceUfFallbackRejectInputs.lean').write_text('''import LNF.Reducible.SourceUfCallerFallbackInputs
import LNF.Reducible.SourceUfRejectCallerInputs

/-! Saved native restore inputs through an actual interrupted rebuild followed
by the rejection graph cleanup. The caller result derives the inputs from the
original capture. These are restore preconditions, not full rollback, branch
selection, catch dispatch, or execution of the restore helper. Fixed registered
vertex edge-update scope; graph cleanup has no newly registered node loop. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+head+body+'\n'+head2+body2+'\nend LNF.Reducible.DfsD3\n')
print('Created two exact failed-fallback/cleanup composition roots.')
