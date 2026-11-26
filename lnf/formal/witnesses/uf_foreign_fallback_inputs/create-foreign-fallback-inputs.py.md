from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
old=(f/'SourceUfCallerFallbackInputs.lean').read_text()
private=old[old.index('private theorem assign_set'):old.index('theorem sourceUfCaller_registrationDfsFallback_savedInputs')]
rows=(f/'SourceUfRejectPairedRollback.lean').read_text()
a=rows.index('private theorem dry_registry');b=rows.index('/-- Protect both',a)
registry=rows[a:b].replace('private theorem dry_registry','theorem sourceUfDryCall_graphRegistry')
s=old[old.index('theorem sourceUfCaller_registrationDfsFallback_savedInputs'):old.index('\nend LNF.Reducible.DfsD3')]
s=s.replace('sourceUfCaller_registrationDfsFallback_savedInputs','sourceUfForeignFallbackReject_savedInputs',1)
s=s.replace('probed entered after : OwnedHeap','probed dryAfter entered failed after : OwnedHeap',1)
s=s.replace('    {count cost : Int}', '    {body : Nat}\n    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter .foreign body)\n    {count cost : Int}',1)
s=s.replace('readAttribute probed.heap (.reference self) "fallback_ops"','readAttribute dryAfter.heap (.reference self) "fallback_ops"').replace('ownedTreeAttributeAssign probed self "fallback_ops"','ownedTreeAttributeAssign dryAfter self "fallback_ops"')
s=s.replace('      intervals reverse parents types lp forest none entered after) :','      intervals reverse parents types lp forest none entered failed)\n    {hadSucc hadPred : Bool}\n    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed after) :',1)
s=s.replace('  have initial := sourceUfCaller_registrationDfsProbeSavedMemory','  have probeInputs := sourceUfCaller_registrationDfsProbeSavedMemory',1)
s=s.replace('  have probedStorage := initial.2.2.2.2.2.2.2','''  have probedStorage := probeInputs.2.2.2.2.2.2.2
  have dryStorage := sourceUfDryCall_storage probedStorage.core.live probedStorage.core.fields dry
  have dryGraph := sourceUfDryCall_graphRegistry probedStorage.successors dry
  have dryOwner := dryStorage.2.2 _ _ probedOwner
  have initial := sourceUfDryCall_savedInputs probedStorage.core.live probeInputs.1 probeInputs.2.1
    probeInputs.2.2.1 probeInputs.2.2.2.1 probeInputs.2.2.2.2.1 probeInputs.2.2.2.2.2.1
    probeInputs.2.2.2.2.2.2.1 dry''',1)
s=s.replace('assign_graph probedStorage.successors fallbackWrite','assign_graph dryGraph.1 fallbackWrite').replace('ownedTreeAttributeAssign_live probedStorage.core.live fallbackWrite','ownedTreeAttributeAssign_live dryStorage.1 fallbackWrite').replace('using probedOwner\n  exact','using dryOwner\n  have failedInputs :=',1)
s=s.replace('  have failedInputs := sourceUfFallbackFailure_savedInputs','  have failedInputs := sourceUfFallbackFailure_savedInputs',1)
s+='''
  exact sourceUfRejectGraphCleanup_nativeSavedInputs failedInputs.1 failedInputs.2.1 failedInputs.2.2.1
    failedInputs.2.2.2.1 failedInputs.2.2.2.2.1 failedInputs.2.2.2.2.2.1 failedInputs.2.2.2.2.2.2 cleanup
'''
(f/'SourceUfForeignFallbackInputs.lean').write_text('''import LNF.Reducible.SourceUfFallbackRejectInputs
import LNF.Reducible.SourceUfDryCallStorage
import LNF.Reducible.SourceUfRejectPairedRollback

/-! Original capture/registration/insertion/DFS, actual FOREIGN dry-call return,
then fallback counter/cost, failed rebuild and graph cleanup. Derive all saved
helper inputs at cleanup exit; neither arbitrary post-state memory nor the
fallback selection/catch/full helper result is assumed or claimed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+private+registry+s+'\nend LNF.Reducible.DfsD3\n')
# Original counter through actual FOREIGN path, without repeating payload proofs.
s=(f/'SourceUfFallbackOriginalCounter.lean').read_text()
a=s.index('theorem sourceUfFallbackReject_originalCounterAndCompletion');b=s.index('\nend LNF.Reducible.DfsD3',a)
s=s[a:b].replace('sourceUfFallbackReject_originalCounterAndCompletion','sourceUfForeignFallbackReject_originalCounterAndCompletion',1)
s=s.replace('probed entered failed','probed dryAfter entered failed',1)
s=s.replace('    (increment : ownedTreeAttributeAssign probed self','    {body : Nat}\n    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter .foreign body)\n    (increment : ownedTreeAttributeAssign dryAfter self',1)
a=s.index('  exact sourceUfFallbackReject_counterAndCompletion')
s=s[:a]+'''  have current := sourceUfDryCall_storage probedCounter.2.1.core.live probedCounter.2.1.core.fields dry
  have graph := sourceUfDryCall_graphRegistry probedCounter.2.1.successors dry
  have currentCounter := sourceUfDryCall_namedField (by decide : "rejected_ops" ≠ "parent") probedCounter.1 dry
  exact sourceUfFallbackReject_counterAndCompletion current.1 graph.1
    (current.2.2 _ _ probedCounter.2.2) currentCounter increment fallback cleanup restore finish
'''
(f/'SourceUfForeignFallbackCounter.lean').write_text('''import LNF.Reducible.SourceUfForeignFallbackInputs
import LNF.Reducible.SourceUfFallbackOriginalCounter
import LNF.Reducible.SourceUfDryCallForestReceiver

/-! Original pre-call rejected_ops through actual FOREIGN dry-call, fallback
failure and complete reject tail. Other restored observations are separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+s+'\nend LNF.Reducible.DfsD3\n')
