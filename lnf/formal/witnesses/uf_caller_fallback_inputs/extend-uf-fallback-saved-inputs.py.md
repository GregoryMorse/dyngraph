import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p=Path('lnf/formal/LNF/Reducible/SourceUfFallbackSavedInputs.lean')
s=p.read_text();a=s.index('theorem sourceUfFallbackFailure_savedInputs');sig=s[a:s.index(' := by\n',a)+7];body=s[s.index('  have dict :',a):s.index('\nend LNF.Reducible.DfsD3',a)]
framebody=body[body.index('  have childRegistry'):]
common=sig[sig.index('    {saved :'):sig.index('    (run :')]
common=common.replace('    (live : StorageLive before) (registry : GraphCellRegistry before graph)\n','').replace('    (callerOwned : before.owners self = some (.privateStorage callerToken))\n','')
result=sig[sig.index('    UfInsertionSavedMemory after'):].removesuffix(' := by\n')
# Private generic packaging has no source-level claim; public roots supply the
# transport only by executed primitive/rebuild proofs.
transport='''    (dict : ∀ address token entries order, before.heap address = some (.dictionary entries order) →
      before.owners address = some (.privateStorage token) →
      after.heap address = some (.dictionary entries order) ∧ after.owners address = some (.privateStorage token))
    (array : ∀ address token values, before.heap address = some (.array values) →
      before.owners address = some (.privateStorage token) → token ≠ 2 → token ≠ 11 →
      after.heap address = some (.array values) ∧ after.owners address = some (.privateStorage token)) :
'''
helper='private theorem savedInputs_nativeFrames {before after : OwnedHeap}\n'+common+transport+result+' := by\n'+framebody+'\n\n'
publicbody=body[:body.index('  have childRegistry')]+'''  exact savedInputs_nativeFrames memory outer contents tupleOwner tuple list rows dict array
'''
s=s[:a]+helper+sig+publicbody
s+='''
/-- The actual leading fallback counter write protects all native saved inputs.
    No unchanged caller attributes are asserted. -/
theorem sourceUfFallbackCounter_savedInputs {before after : OwnedHeap} {self : Nat} {count : Int}
'''+common+'''    (write : ownedTreeAttributeAssign before self "fallback_ops" (.integer (count + 1)) = some after) :
'''+result+''' := by
  have dict : ∀ address token entries order, before.heap address = some (.dictionary entries order) →
      before.owners address = some (.privateStorage token) →
      after.heap address = some (.dictionary entries order) ∧ after.owners address = some (.privateStorage token) := by
    intro address token entries order typed owned
    exact ⟨(ufAttributeAssign_dictionaryFrame typed write).trans typed,
      by simpa only [ownedTreeAttributeAssign_owners write] using owned⟩
  have array : ∀ address token values, before.heap address = some (.array values) →
      before.owners address = some (.privateStorage token) → token ≠ 2 → token ≠ 11 →
      after.heap address = some (.array values) ∧ after.owners address = some (.privateStorage token) := by
    intro address token values typed owned notStack notCursor
    exact ⟨(ufAttributeAssign_arrayFrame typed write).trans typed,
      by simpa only [ownedTreeAttributeAssign_owners write] using owned⟩
  exact savedInputs_nativeFrames memory outer contents tupleOwner tuple list rows dict array

end LNF.Reducible.DfsD3
'''
p.write_text(s)
# Build caller module from the already verified literal DFS ownership proof and
# complete capture/registration/edge/DFS prefix declaration.
p=Path('lnf/formal/LNF/Reducible');old=(p/'SourceCallerInsertionDfs.lean').read_text();a=old.index('theorem sourceCallerInsertionDfsRun_result');b=old.index('\ntheorem sourceCallerInsertionDfsRun_saved',a)
own=old[a:b];own=own[:own.index('    CallerGraphStorage after')]+'''    ∀ address role, before.owners address = some role → after.owners address = some role := by
'''+own[own.index('  cases run with'):own.index('    have current :=')]+'''    exact sourceMaintainedHistory_oldOwners initial history
'''
own=own.replace('sourceCallerInsertionDfsRun_result','sourceCallerInsertionDfsRun_oldOwners')
old=(p/'SourceUfRegistrationDfsProbe.lean').read_text();a=old.index('theorem sourceUfCaller_registrationDfsProbeSavedMemory');b=old.index(' := by\n',a)
oldsig=old[a:b+7];sig=oldsig[:oldsig.index(' :\n    UfInsertionSavedMemory')]
sig=sig.replace('sourceUfCaller_registrationDfsProbeSavedMemory','sourceUfCaller_registrationDfsFallback_savedInputs').replace('{before captured registered inserted after : OwnedHeap}','{before captured registered inserted probed entered after : OwnedHeap} {layout : TreeConstructorLayout}\n    {sources allsources stack visited intervals reverse parents types lp forest : Nat}')
sig=sig.replace('successors x y inserted after)', 'successors x y inserted probed)')
sig+='''
    {count cost : Int}
    (_fallbackRead : readAttribute probed.heap (.reference self) "fallback_ops" = some (.integer count))
    (fallbackWrite : ownedTreeAttributeAssign probed self "fallback_ops" (.integer (count + 1)) = some entered)
    (_costRead : readAttribute entered.heap (.reference self) "last_size" = some (.integer cost))
    (fallback : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
      intervals reverse parents types lp forest none entered after) :
'''+result.replace('tupleValues','(ufInsertionTupleValues targets saved)')+' := by\n'
proof='''  have initial := sourceUfCaller_registrationDfsProbeSavedMemory storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs
  have history := sourceUfInsertionCapture_history storage capture
  have current := maintainedHistory_projection storage history
  have owners := maintainedHistory_oldOwners storage history
  have predStorage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse predecessors :=
    ⟨storage.core,predRegistry⟩
  have currentPred := (maintainedHistory_projection predStorage (sourceUfInsertionCapture_history predStorage capture)).graph
  have frame := sourceUfInsertionCapture_existingFrame capture
  have reg : MaintainedBackendStorage registered targets.tree targets.children targets.intervals targets.reverse successors ∧
      GraphCellRegistry registered predecessors ∧
      (∀ address role, captured.owners address = some role → registered.owners address = some role) := by
    cases registration with
    | register loop =>
      have actual := sourceUfRegisterNodesRun_frames current currentPred (owners _ _ parentOwned) (owners _ _ typeOwned)
        (owners _ _ selfOwned) parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet
        ((frame _ _ lpTyped).trans lpTyped) different (sourceUfInsertionCapture_forestRead lpTyped capture)
        (owners _ _ forestOwned) loop
      exact ⟨actual.1,actual.2.1,actual.2.2.2.1⟩
  have registeredStorage : CallerGraphStorage registered targets.tree targets.children targets.intervals targets.reverse successors predecessors :=
    ⟨reg.1.core,reg.1.graph,reg.2.1⟩
  have insertedStorage := sourceCallerEdgeRun_storage registeredStorage edge
  have insertedOwner : inserted.owners self = some (.privateStorage token) := by
    simpa only [sourceCallerEdgeRun_owners edge] using reg.2.2 _ _ (owners _ _ selfOwned)
  have probedOwner := sourceCallerInsertionDfsRun_oldOwners insertedStorage dfs _ _ insertedOwner
  have probedStorage := initial.2.2.2.2.2.2.2
  have entry := sourceUfFallbackCounter_savedInputs initial.1 initial.2.1 initial.2.2.1 initial.2.2.2.1
    initial.2.2.2.2.1 initial.2.2.2.2.2.1 initial.2.2.2.2.2.2.1 fallbackWrite
  have enteredRegistry := assign_graph probedStorage.successors fallbackWrite
  have enteredLive := ownedTreeAttributeAssign_live probedStorage.core.live fallbackWrite
  have enteredOwner : entered.owners self = some (.privateStorage token) := by
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using probedOwner
  exact sourceUfFallbackFailure_savedInputs enteredLive enteredRegistry enteredOwner entry.1 entry.2.1
    entry.2.2.1 entry.2.2.2.1 entry.2.2.2.2.1 entry.2.2.2.2.2.1 entry.2.2.2.2.2.2 fallback
'''
# Reuse native graph preservation argument already checked for identical actual
# attribute operation (the helpers remain private to avoid unnecessary roots).
old=(p/'SourceUfRebuildDfsStorage.lean').read_text();a=old.index('private theorem assign_set');b=old.index('\nprivate theorem assign_storage',a);graphhelpers=old[a:b]
s='''import LNF.Reducible.SourceUfFallbackSavedInputs

/-! Actual capture/registration/edge/incremental DFS, executed fallback counter
and cost read, then native DFS and failing UF traversal. Dispatch/threshold
selection and catch/rejection are still separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+graphhelpers+'\n\n'+sig+proof+'\nend LNF.Reducible.DfsD3\n'
(p/'SourceUfCallerFallbackInputs.lean').write_text(s)
