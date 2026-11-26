from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');prior=(f/'SourceUfFallbackChildReceiver.lean').read_text()
helpers=prior[prior.index('private theorem assign_set'):prior.index('private theorem snapshotTupleValues_injective')]
helpers=helpers.replace('probed.owners self = some (.privateStorage token) := by','probed.owners self = some (.privateStorage token) ∧\n    (∀ address role, captured.owners address = some role → probed.owners address = some role) := by')
helpers=helpers.replace('actual.1,?_⟩','actual.1,?_,?_⟩')
a=helpers.index('  have atRegistered :=')
helpers=helpers[:a]+'''  · have atRegistered := reg.2.2.2 _ _ (owners _ _ selfOwned)
    have atInserted : inserted.owners self = some (.privateStorage token) := by
      simpa only [sourceCallerEdgeRun_owners edge] using atRegistered
    exact sourceCallerInsertionDfsRun_oldOwners insertedStorage dfs _ _ atInserted
  · intro address role owned
    have atRegistered := reg.2.2.2 address role owned
    have atInserted : inserted.owners address = some role := by
      simpa only [sourceCallerEdgeRun_owners edge] using atRegistered
    exact sourceCallerInsertionDfsRun_oldOwners insertedStorage dfs address role atInserted

'''
point=(f/'SourceRebuildOldTreeAttributes.lean').read_text();point=point[point.index('private def PointFrame'):point.index('private theorem constructor_point')]
a=prior.index('theorem sourceUfFallbackReject_restoreChild_receiver');b=prior.index('\n    {sliced :',a)
header=prior[a:b].replace('sourceUfFallbackReject_restoreChild_receiver','sourceUfFallbackReject_restorePrefix_entryMemory')
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different'
chron='forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun'
body=''' :
    TreeFieldRegistry after targets.tree ∧
    (∀ address role, captured.owners address = some role → after.owners address = some role) := by
  have caller := caller_context ARGS forestOwned reads items capture registration edge dfs
  have callerFrame := sourceUfCaller_registrationDfs_treeAttributeFrame ARGS lpOwned
    forestOwned reads items capture registration edge dfs
  have treeOwned := caller.2.1.core.fields.owned
  have separate : targets.tree ≠ self := storage_roles_separate _ _ _ _ _ treeOwned caller.2.2.1 (by simp)
  have counterFrame := assign_point separate fallbackWrite
  have enteredCaller : entered.owners self = some (.privateStorage token) := by
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using caller.2.2.1
  have enteredLive := ownedTreeAttributeAssign_live caller.2.1.core.live fallbackWrite
  have enteredRegistry := assign_graph caller.2.1.successors fallbackWrite
  have failedOwners := sourceUfFallbackFailure_oldOwners enteredLive enteredRegistry enteredCaller fallback
  obtain ⟨entries,fieldOrder,typed⟩ := storage.core.fields.attributes
  have enteredTyped := counterFrame.1.trans (callerFrame.trans typed)
  have failedFrame := sourceUfFallbackFailure_oldTreeAttributeFrame enteredLive enteredRegistry
    enteredTyped (counterFrame.2.trans treeOwned) enteredCaller fallback
  have cleanupFrame := sourceUfRejectGraphCleanup_frames cleanup
  have cleanFrame := cleanupFrame.2 _ _ (failedFrame.1.trans enteredTyped) (by trivial)
  have prefixFrame : PointFrame cleaned after targets.tree := by
    cases prefixRun with
    | restore outerUnpack treeLocal intervalLocal reverseLocal snapshotLocal innerUnpack treeWrite intervalWrite reverseWrite =>
      exact point_trans (point_trans (assign_point separate treeWrite)
        (assign_point separate intervalWrite)) (assign_point separate reverseWrite)
  have afterOwners : ∀ address role, captured.owners address = some role → after.owners address = some role := by
    intro address role owned
    have probedOwned := caller.2.2.2 address role owned
    have enteredOwned : entered.owners address = some role := by
      simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using probedOwned
    have failedOwned := failedOwners address role enteredOwned
    have cleanOwned : cleaned.owners address = some role := by
      simpa only [cleanupFrame.1] using failedOwned
    cases prefixRun with
    | restore outerUnpack treeLocal intervalLocal reverseLocal snapshotLocal innerUnpack treeWrite intervalWrite reverseWrite =>
      simpa only [ownedTreeAttributeAssign_owners reverseWrite,ownedTreeAttributeAssign_owners intervalWrite,
        ownedTreeAttributeAssign_owners treeWrite] using cleanOwned
  have history := sourceUfInsertionCapture_history storage capture
  have beforeOwners : ∀ address role, before.owners address = some role → after.owners address = some role :=
    fun address role owned => afterOwners address role (maintainedHistory_oldOwners storage history address role owned)
  have objectFrame := prefixFrame.1.trans (cleanFrame.trans (failedFrame.1.trans (counterFrame.1.trans callerFrame)))
  refine ⟨⟨beforeOwners _ _ storage.core.fields.owned,⟨entries,fieldOrder,objectFrame.trans typed⟩,?_⟩,afterOwners⟩
  intro name role declared receiver read
  have oldRead : readAttribute before.heap (.reference targets.tree) name = some receiver := by
    simpa only [readAttribute,objectFrame] using read
  obtain ⟨address,equal,owned⟩ := storage.core.fields.fields name role declared receiver oldRead
  exact ⟨address,equal,beforeOwners address role owned⟩
'''.replace('ARGS',args)
header2=header.replace('sourceUfFallbackReject_restorePrefix_entryMemory','sourceUfFallbackReject_restoreChild_entryMemory')
body2='''
    {rows : List UfSavedRow} {childState : OwnedHeap}
    (restore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children rows after childState) :
    TreeFieldRegistry childState targets.tree ∧ UfInsertionSavedMemory childState saved ∧
    (∀ address role, captured.owners address = some role → childState.owners address = some role) ∧
    PrivateStorageFrame after childState ∧
    childState.heap saved.intervalRows = captured.heap saved.intervalRows ∧
    (∀ intervalRows : List UfSavedRow, (∀ row, row ∈ intervalRows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values) →
      ∀ row, row ∈ intervalRows → childState.heap row.source = captured.heap row.source) := by
  have current := sourceUfFallbackReject_restorePrefix_entryMemory ARGS lpOwned CHRON
  have inputs := sourceUfFallbackReject_restorePrefix_savedInputs ARGS CHRON
  have frames := sourceUfFallbackReject_restorePrefix_savedRowFrames ARGS CHRON
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have normalized := sourceUfOldRowsRestoreRun_normalized contents.children contents.dfs.children
    frames.1 frames.2.2.1 restore
  have oldOwners := sourceUfCapture_childRowOwners storage reads capture normalized.2
  have currentOwners : ∀ row, row ∈ ufNormalizeSavedRows data.dfs.children rows →
      after.owners row.row = some (.childList row.key) :=
    fun row member => current.2 _ _ (oldOwners row member)
  have history := sourceUfInsertionCapture_history storage capture
  have targetOwner := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have frame := sourceUfOldRowsRestore_entryFrame current.1 currentOwners (by intro key token; simp)
    (current.2 _ _ targetOwner) (by intro token; simp) normalized.1
  have memory : UfInsertionSavedMemory childState saved := ⟨snapshotSavedMemory_privateFrame inputs.1.dfs frame.1,
    (frame.1 _ _ inputs.1.childRowsOwned).2.trans inputs.1.childRowsOwned,
    (frame.1 _ _ inputs.1.intervalRowsOwned).2.trans inputs.1.intervalRowsOwned⟩
  refine ⟨frame.2.1,memory,?_,frame.1,(frame.1 _ _ inputs.1.intervalRowsOwned).1.trans frames.2.1,?_⟩
  · intro address role owned
    simpa only [frame.2.2] using current.2 address role owned
  · intro intervalRows intervalSelection row member
    have capturedMemory := sourceUfInsertionCapture_savedMemory storage capture
    obtain ⟨cell,values,reference,owned,array⟩ := capturedMemory.dfs.intervalCells.cells _ _ (intervalSelection row member).2.1
    have equal := Value.reference.inj reference
    subst cell
    exact (frame.1 _ _ (current.2 _ _ owned)).1.trans
      (frames.2.2.2.2.2 intervalRows intervalSelection row member)
'''.replace('ARGS',args).replace('CHRON',chron)
s='''import LNF.Reducible.SourceUfFallbackRetainedOwners

/-! Native entry memory for the fallback helper child block. Derive the old
    tree registry, captured owner transport and protected interval saved rows
    from the actual full prefix; normalize actual row values internally. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+point+helpers+header+body+'\n'+header2+body2+'\nend LNF.Reducible.DfsD3\n'
(f/'SourceUfFallbackChildEntry.lean').write_text(s)
