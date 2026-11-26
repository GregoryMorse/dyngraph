import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceUfDryCallRestoreStorage.lean').read_text();a=s.index('theorem sourceUfDryCall_restorePrefix_storage');b=s.index(' :\n    StorageLive after',a)
base=s[a:b].replace('dryAfter after : OwnedHeap','dryAfter prefixState : OwnedHeap').replace('dryAfter after)', 'dryAfter prefixState)')
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs dry prefixRun'
old=(f/'SourceUfChildRestoreEntry.lean').read_text();a=old.index('    (selection :',old.index('theorem sourceUfCapture_prefix_restoreChild_entryMemory'));b=old.index(' := by',a)
entrytail=old[a:b].replace('rows prefixState after)', 'rows prefixState childState)').replace('TreeFieldRegistry after','TreeFieldRegistry childState').replace('UfInsertionSavedMemory after','UfInsertionSavedMemory childState').replace('after.owners = captured.owners','(∀ address role, captured.owners address = some role → childState.owners address = some role)').replace('after.heap','childState.heap')
entry=base.replace('sourceUfDryCall_restorePrefix_storage','sourceUfDryCall_restoreChild_entryMemory')+'\n    {rows intervalRows : List UfSavedRow} {childState : OwnedHeap}\n'+entrytail+''' := by
  have current := sourceUfDryCall_restorePrefix_storage '''+args+'''
  have inputs := sourceUfDryCall_restorePrefix_savedInputs '''+args+'''
  have frames := sourceUfDryCall_restorePrefix_savedRowFrames '''+args+'''
  have oldOwners := sourceUfCapture_childRowOwners storage reads capture selection
  have currentOwners : ∀ row, row ∈ rows → prefixState.owners row.row = some (.childList row.key) :=
    fun row member => current.2.2 _ _ (oldOwners row member)
  have history := sourceUfInsertionCapture_history storage capture
  have targetOwner := maintainedHistory_oldOwners storage history _ _ (childRegistry_dictionaryOwned storage.core.children)
  have frame := sourceUfOldRowsRestore_entryFrame current.2.1 currentOwners (by intro key token; simp)
    (current.2.2 _ _ targetOwner) (by intro token; simp) restore
  have memory : UfInsertionSavedMemory childState saved := ⟨snapshotSavedMemory_privateFrame inputs.1.dfs frame.1,
    (frame.1 _ _ inputs.1.childRowsOwned).2.trans inputs.1.childRowsOwned,
    (frame.1 _ _ inputs.1.intervalRowsOwned).2.trans inputs.1.intervalRowsOwned⟩
  refine ⟨frame.2.1,memory,?_,(frame.1 _ _ inputs.1.intervalRowsOwned).1.trans frames.2.1,?_⟩
  · intro address role owned
    simpa only [frame.2.2] using current.2.2 address role owned
  · intro row member
    have capturedMemory := sourceUfInsertionCapture_savedMemory storage capture
    obtain ⟨cell,values,reference,owned,array⟩ := capturedMemory.dfs.intervalCells.cells _ _ (intervalSelection row member).2.1
    have equal := Value.reference.inj reference
    subst cell
    exact (frame.1 _ _ (current.2.2 _ _ owned)).1.trans
      (frames.2.2.2.2.2.1 intervalRows intervalSelection row member)

'''
old=(f/'SourceUfTwoRows.lean').read_text();a=old.index('    (childSelection :',old.index('theorem sourceUfInsertionRestore_twoRows'));b=old.index(' := by',a)
tail=old[a:b]
body=old[b+len(' := by'):old.index('\nend LNF.Reducible.DfsD3',b)]
a=body.index('  have prefixFrames');b=body.index('  have childOwnersCaptured')
body=body[:a]+'''  have entry := sourceUfDryCall_restorePrefix_storage '''+args+'''
  have frames := sourceUfDryCall_restorePrefix_savedRowFrames '''+args+'''
  have childFull := sourceUfDryCall_restorePrefix_childrenRestore '''+args+''' childSelection childComplete childRestore
  have childResult := And.intro childFull.1 childFull.2.2
  have childMemory := sourceUfDryCall_restoreChild_entryMemory '''+args+''' childSelection intervalSelection childRestore
'''+body[b:]
# Each old map-equality transport is replaced by the derived retained-role function.
body=body.replace('simpa only [childMemory.2.2.1] using childOwnersCaptured','exact fun row member => childMemory.2.2.1 _ _ (childOwnersCaptured row member)')
body=body.replace('simpa only [childMemory.2.2.1] using owned','exact childMemory.2.2.1 _ _ owned')
body=body.replace('simpa only [childMemory.2.2.1] using intervalOwnerCaptured','exact childMemory.2.2.1 _ _ intervalOwnerCaptured')
body=body.replace('simpa only [interOwners,childMemory.2.2.1] using intervalOwnersCaptured','exact fun row member => by simpa only [interOwners] using childMemory.2.2.1 _ _ (intervalOwnersCaptured row member)')
body=body.replace('simpa only [childMemory.2.2.1] using childOwnerCaptured','exact childMemory.2.2.1 _ _ childOwnerCaptured')
body=body.replace('simpa only [childMemory.2.2.1] using capturedOwner','exact childMemory.2.2.1 _ _ capturedOwner')
a=body.index('  have operationFrames');b=body.index('  obtain ⟨clock⟩',a)
body=body[:a]+'''  obtain ⟨intervalEntries,intervalOrder,intervalAtPrefix⟩ := frames.2.2.2.2.2.2.2
  obtain ⟨live,liveOrder,intervalAtChild⟩ := sourceUfOldRowsRestore_dictionaryType intervalAtPrefix childRestore
'''+body[b:]
two=base.replace('sourceUfDryCall_restorePrefix_storage','sourceUfDryCall_restoreRows_twoRows')+'\n    {childRows intervalRows : List UfSavedRow} {childState interState after : OwnedHeap}\n'+tail+' := by'+body+'\n'
# Extend to reverse restore, adapting the existing complete sequence proof.
old=(f/'SourceUfReverseRows.lean').read_text();a=old.index('    (childSelection :',old.index('theorem sourceUfInsertionRestore_twoRows_reverse'));b=old.index(' := by',a)
revTail=old[a:b];revBody=old[b+len(' := by'):old.index('\nend LNF.Reducible.DfsD3',b)]
a=revBody.index('  have rowsResult');b=revBody.index('  have history',a)
revBody=revBody[:a]+'''  have rowsResult := sourceUfDryCall_restoreRows_twoRows '''+args+''' childSelection intervalSelection childComplete intervalComplete childRestore interleave intervalRestore
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have current := sourceUfDryCall_restorePrefix_storage '''+args+'''
  have inputs := sourceUfDryCall_restorePrefix_savedInputs '''+args+'''
  have childMemory := sourceUfDryCall_restoreChild_entryMemory '''+args+''' childSelection intervalSelection childRestore
'''+revBody[b:]
revBody=revBody.replace('simpa only [entry.2.2] using childOwnersCaptured','exact fun row member => current.2.2 _ _ (childOwnersCaptured row member)')
revBody=revBody.replace('simpa only [entry.2.2] using childTargetCaptured','exact current.2.2 _ _ childTargetCaptured').replace('sourceUfOldRowsRestore_entryFrame entry.1','sourceUfOldRowsRestore_entryFrame current.2.1')
revBody=revBody.replace('simpa only [interOwners,childMemory.2.2.1] using intervalOwnersCaptured','exact fun row member => by simpa only [interOwners] using childMemory.2.2.1 _ _ (intervalOwnersCaptured row member)')
revBody=revBody.replace('simpa only [interOwners,childMemory.2.2.1] using intervalOwnerCaptured','simpa only [interOwners] using childMemory.2.2.1 _ _ intervalOwnerCaptured')
a=revBody.index('  have rowOwners :');b=revBody.index('  have reverseSourceOwner',a)
revBody=revBody[:a]+'''  have rowOwners : ∀ address role, captured.owners address = some role → rowState.owners address = some role := by
    intro address role owned
    simpa only [intervalFrame.2.2,interOwners] using childMemory.2.2.1 address role owned
  have reverseTarget := rowOwners _ _ reverseOwnerCaptured
'''+revBody[b:]
a=revBody.index('  have reverseProtectedProbe');b=revBody.index('  have different :=',a)
revBody=revBody[:a]+'''  have reverseProtectedChild := (childFrame.1 _ _ inputs.1.dfs.reverseOwned).1
  have reverseProtectedInter := (interFrame _ _ childMemory.2.1.dfs.reverseOwned).1
  have reverseProtectedRows := (intervalFrame.1 _ _ interMemory.reverseOwned).1
  have savedReverse : rowState.heap saved.dfs.reverse = some (.dictionary data.dfs.reverse data.dfs.reverseOrder) :=
    reverseProtectedRows.trans (reverseProtectedInter.trans (reverseProtectedChild.trans inputs.2.2.1.dfs.reverse))
  have reverseTyped : ∃ entries order, rowState.heap targets.reverse = some (.dictionary entries order) := by
    cases reverseRestore with
    | restore clear update => exact snapshotDictionaryClear_beforeType clear
  obtain ⟨rowEntries,rowOrder,rowReverse⟩ := reverseTyped
'''+revBody[b:]
revBody=revBody.replace('simpa only [rowOwners] using childTargetCaptured','exact rowOwners _ _ childTargetCaptured').replace('simpa only [rowOwners] using intervalOwnerCaptured','exact rowOwners _ _ intervalOwnerCaptured').replace('simpa only [rowOwners] using capturedOwner','exact rowOwners _ _ capturedOwner')
rev=base.replace('sourceUfDryCall_restorePrefix_storage','sourceUfDryCall_restoreRows_sequence')+'\n    {childRows intervalRows : List UfSavedRow} {childState interState rowState after : OwnedHeap}\n'+revTail+' := by'+revBody+'\n'
(f/'SourceUfDryCallRestoreSequence.lean').write_text('''import LNF.Reducible.SourceUfDryCallRestoreStorage

/-! Source-ordered child/interleaved/interval/reverse UF restoration after actual
    registration, paired insertion, DFS, selected dry call and restore prefix.
    Every subsequent subphase input is derived; fresh owners are allowed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+entry+two+rev+'end LNF.Reducible.DfsD3\n')
