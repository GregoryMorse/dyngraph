import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs'
prefix=(f/'SourceUfDryCallRestorePrefix.lean').read_text().split('theorem sourceUfDryCall_restorePrefix_savedInputs',1)[1].split('\nend LNF.',1)[0]
prefix='theorem sourceUfDryReject_restorePrefix_savedInputs'+prefix
prefix=prefix.replace('probed dryAfter after : OwnedHeap','probed dryAfter cleaned after : OwnedHeap')
prefix=prefix.replace('    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter after)', '''    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after)''')
prefix=prefix.replace('sourceUfCaller_registrationDfsDryCall_savedInputs','sourceUfCaller_dryRejectCleanup_savedInputs').replace('forestOwned reads items capture registration edge dfs dry\n','forestOwned reads items capture registration edge dfs dry cleanup\n')
old=(f/'SourceUfDryCallRestoreStorage.lean').read_text()
private=old.split('private theorem caller_storage',1)[1].split('theorem sourceUfDryCall_restorePrefix_storage',1)[0]
storage='theorem sourceUfDryReject_restorePrefix_storage'+old.split('theorem sourceUfDryCall_restorePrefix_storage',1)[1].split('\nend LNF.',1)[0]
storage=storage.replace('probed dryAfter after : OwnedHeap','probed dryAfter cleaned after : OwnedHeap')
storage=storage.replace('    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter after)', '''    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after)''')
storage=storage.replace('  have scalar := sourceUfPrefix_scalarWrites prefixRun','''  have current := cleanup_storage probe.1 probe.2.1 cleanup
  have scalar := sourceUfPrefix_scalarWrites prefixRun''')
storage=storage.replace('sourceUfScalarWrites_live probe.1 scalar','sourceUfScalarWrites_live current.1 scalar').replace('sourceUfScalarWrites_treeRegistry probe.2.1 scalar','sourceUfScalarWrites_treeRegistry current.2.1 scalar')
storage=storage.replace('  simpa only [sourceUfScalarWrites_owners scalar] using atDry','  simpa only [sourceUfScalarWrites_owners scalar] using current.2.2 address role atDry')
s='''import LNF.Reducible.SourceUfRejectCallerInputs

/-! Necessary helper entry facts AFTER actual rejection cleanup. The complete
    literal prefix restores its three self references and protects saved inputs.
    Current live storage/tree fields and captured owners are derived through
    actual native cleanup, without an AFTER storage certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem discard_storage {before after : OwnedHeap} {tree dictionary : Nat} {key value : Int} {had : Bool}
    (live : StorageLive before) (fields : TreeFieldRegistry before tree)
    (run : SourceUfRejectDiscardRun dictionary key value had before after) :
    StorageLive after ∧ TreeFieldRegistry after tree := by
  cases run with
  | skip => exact ⟨live,fields⟩
  | discard read call =>
    have afterLive := sourceLnfEffectHistory_live live (sourceLnfNativeSet_effectHistory call)
    refine ⟨afterLive,?_⟩
    rcases sourceNativeGraphSetRun_primitive call with same | mutation
    · simpa only [same] using fields
    · exact (treeFieldRegistry_set fields mutation).1

private theorem cleanup_storage {before after : OwnedHeap} {tree succ pred : Nat} {x y : Int} {hadSucc hadPred : Bool}
    (live : StorageLive before) (fields : TreeFieldRegistry before tree)
    (run : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred before after) :
    StorageLive after ∧ TreeFieldRegistry after tree ∧
      (∀ address role, before.owners address = some role → after.owners address = some role) := by
  have owners := (sourceUfRejectGraphCleanup_frames run).1
  cases run with
  | cleanup successor predecessor =>
    have first := discard_storage live fields successor
    have second := discard_storage first.1 first.2 predecessor
    exact ⟨second.1,second.2,fun address role owned => by rw [owners]; exact owned⟩

'''
s+='private theorem caller_storage'+private+'\n'+prefix+'\n'+storage+'\nend LNF.Reducible.DfsD3\n'
(f/'SourceUfDryRejectPrefix.lean').write_text(s)
