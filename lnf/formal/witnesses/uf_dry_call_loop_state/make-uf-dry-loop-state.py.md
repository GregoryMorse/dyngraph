import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceUfDryCallLoopInputs.lean').read_text();b=s[s.index('theorem sourceUfDryCall_restoreForest_loopInputs'):];sig=b[:b.index(' :\n    forestAfter.heap')].replace('sourceUfDryCall_restoreForest_loopInputs','sourceUfDryCall_restoreLoop_state')
sig+='\n    {final : OwnedHeap}\n    (loopRun : SourceUfLoopRestoreRun self outer forestAfter final)'
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different'
base=args+' forestOwned reads items capture registration edge dfs dry'
full=args+' lpOwned forestOwned reads items capture registration edge dfs dry outerUnpack prefixRun childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore reverseRestore forestRun'
old=(f/'SourceUfLoopDictionaries.lean').read_text();fresh=old[old.index('  have fresh := sourceUfInsertionCapture_loopDictionariesFresh capture',old.index('theorem sourceUfInsertionRestore_loopDictionaries')):old.index('  have tupleCaptured :=',old.index('theorem sourceUfInsertionRestore_loopDictionaries'))]
s='''import LNF.Reducible.SourceUfDryCallLoopInputs

/-! Final loop dictionaries, counts, scheduler and references after the actual
capture/registration/edge/DFS/dry-call and source-ordered restore phases. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+sig+''' :
    final.heap targets.parents = before.heap targets.parents ∧
    final.heap targets.types = before.heap targets.types ∧
    final.heap targets.counts = before.heap targets.counts ∧
    readAttribute final.heap (.reference self) "work" = some (.integer targets.work) ∧
    readAttribute final.heap (.reference self) "last_size" = some (.integer targets.lastSize) ∧
    readAttribute final.heap (.reference self) "loopParent" = some (.reference targets.parents) ∧
    readAttribute final.heap (.reference self) "looptype" = some (.reference targets.types) ∧
    readAttribute final.heap (.reference self) "loopcounts" = some (.reference targets.counts) := by
  have inputs := sourceUfDryCall_restoreForest_loopInputs '''+full+'\n'+fresh+'''  have savedInputs := sourceUfCaller_registrationDfsDryCall_savedInputs '''+base+'''
  have outerValues : outer = ufInsertionTupleValues targets saved := by
    cases outerUnpack with
    | unpack read length => exact Object.array.inj (Option.some.inj (read.symm.trans savedInputs.2.2.2.2.1))
  have dictionaries := sourceUfLoopRestore_dictionaries outerValues inputs.1 inputs.2.1
    parentSeparate typeParentSeparate typeSeparate originalAlias loopRun
  have counts := sourceUfLoopRestore_countsAndSchedule outerValues inputs.2.2.1 loopRun
  have references := sourceUfLoopRestore_references outerValues loopRun
  exact ⟨dictionaries.1.trans reads.parents.symm,dictionaries.2.trans reads.types.symm,
    counts.1.trans reads.counts.symm,counts.2.1,counts.2.2,references⟩

end LNF.Reducible.DfsD3
'''
(f/'SourceUfDryCallLoopState.lean').write_text(s)
