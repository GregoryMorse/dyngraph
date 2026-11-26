import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s='''import LNF.Reducible.SourceUfFallbackRestoreEntry

/-! A successfully executed old-row block supplies its own target dictionary
shape. Invert the actual clear after its array-only slice loop. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem array_dictionary_before {before after : Heap} {address : Nat}
    {entries : Int → Option Value} {order : List Int}
    (run : ArrayMutation before after)
    (typed : after address = some (.dictionary entries order)) :
    before address = some (.dictionary entries order) := by
  cases run with
  | @change changed old new read =>
    have different : address ≠ changed := by
      intro same
      subst address
      simp only [replaceObject_at] at typed
      cases typed
    exact (replaceObject_other before changed address (.array new) different).symm.trans typed

private theorem loop_dictionary_before {before after : OwnedHeap} {oldRows savedRows address : Nat}
    {rows : List UfSavedRow} {entries : Int → Option Value} {order : List Int}
    (run : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before after)
    (typed : after.heap address = some (.dictionary entries order)) :
    before.heap address = some (.dictionary entries order) := by
  induction run with
  | done => exact typed
  | next head tail ih =>
    have middle := ih typed
    cases head with
    | restore targetRead sourceRead slice =>
      exact array_dictionary_before (arraySliceAssign_mutation slice) middle

private theorem clear_dictionary_before {heap after : Heap} {target : Nat}
    (run : dictionaryClear heap (.reference target) = some after) :
    ∃ entries order, heap target = some (.dictionary entries order) := by
  cases typed : heap target <;> simp [dictionaryClear,typed] at run
  rename_i object
  cases object <;> simp at run
  exact ⟨_,_,rfl⟩

theorem sourceUfOldRowsRestore_entryDictionary {before after : OwnedHeap}
    {target oldRows savedRows : Nat} {rows : List UfSavedRow}
    (run : SourceUfOldRowsRestoreRun target oldRows savedRows rows before after) :
    ∃ entries order, before.heap target = some (.dictionary entries order) := by
  cases run with
  | restore rowsRun dictionaryRun =>
    cases dictionaryRun with
    | restore clear update =>
      obtain ⟨entries,order,typed⟩ := clear_dictionary_before clear
      cases rowsRun with
      | restore iteration keys loop =>
        exact ⟨entries,order,loop_dictionary_before loop typed⟩

end LNF.Reducible.DfsD3
'''
# Use explicit clear heap target expression, avoiding an unconstrained match metavariable.
s=s.replace('cases typed : _ <;> simp only [dictionaryClear,typed] at clear','cases typed : _ <;> simp only [dictionaryClear,typed] at clear')
(f/'SourceUfRestoreRuntimeTypes.lean').write_text(s)
# Native caller context: extend existing snapshot-frame proof with original caller ownership.
src=(f/'SourceUfDryCallRestoreRows.lean').read_text();a=src.index('private theorem caller_snapshotFrame');b=src.index('\ntheorem ',a)
ctx=src[a:b].replace('caller_snapshotFrame','caller_context')
ctx=ctx.replace('CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors := by','CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors ∧\n    probed.owners self = some (.privateStorage token) := by')
ctx=ctx.replace('GraphCellRegistry registered predecessors ∧ SnapshotPayloadFrame captured registered := by','GraphCellRegistry registered predecessors ∧ SnapshotPayloadFrame captured registered ∧\n      (∀ address role, captured.owners address = some role → registered.owners address = some role) := by')
ctx=ctx.replace('actual.2.2.2.2.1⟩','actual.2.2.2.2.1,actual.2.2.2.1⟩')
ctx=ctx.replace('snapshotPayloadFrame_trans reg.2.2\n','snapshotPayloadFrame_trans reg.2.2.1\n')
ctx=ctx.replace('actual.2.1),actual.1⟩','actual.2.1),actual.1,?_⟩\n  have atRegistered := reg.2.2.2 _ _ (owners _ _ selfOwned)\n  have atInserted : inserted.owners self = some (.privateStorage token) := by\n    simpa only [sourceCallerEdgeRun_owners edge] using atRegistered\n  exact sourceCallerInsertionDfsRun_oldOwners insertedStorage dfs _ _ atInserted')
ctx=ctx.replace('  exact ⟨snapshotPayloadFrame_trans reg.2.2.1','  refine ⟨snapshotPayloadFrame_trans reg.2.2.1')
# Reuse literal attribute assignment native graph-registry proof.
src=(f/'SourceUfCallerFallbackInputs.lean').read_text();a=src.index('private theorem assign_set');b=src.index('\ntheorem ',a);assign=src[a:b]
s='''import LNF.Reducible.SourceUfRestoreRuntimeTypes

/-! Actual fallback and cleanup preserve captured saved row receivers and
arrays. Compose these frames with actual helper prefix and source row loops;
no desired AFTER frame/type/content premise is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+assign+'\n'+ctx+'\n'
src=(f/'SourceUfFallbackRestoreEntry.lean').read_text();a=src.index('theorem sourceUfFallbackReject_restorePrefix_savedInputs');sig=src[a:src.index(' :\n    UfInsertionSavedMemory',a)]
args='''storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs'''
fullargs=args+' _fallbackRead fallbackWrite _costRead fallback cleanup prefixRun'
old=(f/'SourceUfDryRejectRows.lean').read_text();a=old.index('theorem sourceUfDryReject_restorePrefix_savedRowFrames');a=old.index(' :\n    after.heap',a);b=old.index(' := by',a)
conclusion=old[a:b];conclusion=conclusion[:conclusion.index(' ∧\n    (∃ entries order, after.heap targets.children')]
s+=sig.replace('sourceUfFallbackReject_restorePrefix_savedInputs','sourceUfFallbackReject_restorePrefix_savedRowFrames')+conclusion+''' := by
  have caller := caller_context '''+args+'''
  have probed := sourceUfCaller_registrationDfsProbeSavedMemory '''+args+'''
  have probedStorage := probed.2.2.2.2.2.2.2
  have enteredLive := ownedTreeAttributeAssign_live probedStorage.core.live fallbackWrite
  have enteredRegistry := assign_graph probedStorage.successors fallbackWrite
  have enteredOwner : entered.owners self = some (.privateStorage token) := by
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using caller.2.2
  have memory := sourceUfInsertionCapture_savedMemory storage capture
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have dictionary : ∀ address entries order key,
      captured.heap address = some (.dictionary entries order) →
      captured.owners address = some (.privateStorage key) → SnapshotPayloadRegion (.privateStorage key) →
      after.heap address = captured.heap address := by
    intro address entries order key typed owned region
    have first := caller.1 _ _ owned region
    have atProbe := first.1.trans typed
    have counter := ufAttributeAssign_dictionaryFrame atProbe fallbackWrite
    have atEntered := counter.trans atProbe
    have enteredOwned : entered.owners address = some (.privateStorage key) := by
      simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using first.2.trans owned
    have failed := sourceUfFallbackFailure_savedDictionaryFrame enteredLive enteredRegistry enteredOwner
      atEntered enteredOwned fallback
    have clean := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ (failed.1.trans atEntered) trivial
    have prefixFrame := sourceUfRestorePrefix_dictionaryFrame (clean.trans (failed.1.trans atEntered)) prefixRun
    exact prefixFrame.trans (clean.trans (failed.1.trans (counter.trans first.1)))
  have array : ∀ address values key,
      captured.heap address = some (.array values) →
      captured.owners address = some (.privateStorage key) → SnapshotPayloadRegion (.privateStorage key) →
      key ≠ 2 → key ≠ 11 → after.heap address = captured.heap address := by
    intro address values key typed owned region notStack notCursor
    have first := caller.1 _ _ owned region
    have atProbe := first.1.trans typed
    have counter := ufAttributeAssign_arrayFrame atProbe fallbackWrite
    have atEntered := counter.trans atProbe
    have enteredOwned : entered.owners address = some (.privateStorage key) := by
      simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using first.2.trans owned
    have failed := sourceUfFallbackFailure_savedArrayFrame enteredLive enteredRegistry enteredOwner
      atEntered enteredOwned notStack notCursor fallback
    have clean := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ (failed.1.trans atEntered) trivial
    have prefixFrame := sourceUfRestorePrefix_arrayFrame (clean.trans (failed.1.trans atEntered)) prefixRun
    exact prefixFrame.trans (clean.trans (failed.1.trans (counter.trans first.1)))
  refine ⟨dictionary _ _ _ 30 contents.children memory.childRowsOwned (by simp [SnapshotPayloadRegion,restoreTemporaryRole]),
    dictionary _ _ _ 30 contents.intervals memory.intervalRowsOwned (by simp [SnapshotPayloadRegion,restoreTemporaryRole]),
    dictionary _ _ _ 7 contents.dfs.children.typed memory.dfs.childrenOwned (by simp [SnapshotPayloadRegion,restoreTemporaryRole]),
    dictionary _ _ _ 7 contents.dfs.intervals.typed memory.dfs.intervalsOwned (by simp [SnapshotPayloadRegion,restoreTemporaryRole]),?_,?_⟩
  · intro rows selection row member
    obtain ⟨cell,values,reference,owned,typed⟩ := memory.dfs.childCells.cells row.key (.reference row.source) (selection row member).2.1
    have equal := Value.reference.inj reference
    subst cell
    exact array _ _ 33 typed owned (by simp [SnapshotPayloadRegion,restoreTemporaryRole]) (by decide) (by decide)
  · intro rows selection row member
    obtain ⟨cell,values,reference,owned,typed⟩ := memory.dfs.intervalCells.cells row.key (.reference row.source) (selection row member).2.1
    have equal := Value.reference.inj reference
    subst cell
    exact array _ _ 34 typed owned (by simp [SnapshotPayloadRegion,restoreTemporaryRole]) (by decide) (by decide)

'''
a=old.index('theorem sourceUfDryReject_restorePrefix_rowsDomain');a=old.index(' :\n    (∀ rows',a);b=old.index(' := by',a)
conclusion=old[a:b]
s+=sig.replace('sourceUfFallbackReject_restorePrefix_savedInputs','sourceUfFallbackReject_restorePrefix_rowsDomain')+conclusion+''' := by
  have frames := sourceUfFallbackReject_restorePrefix_savedRowFrames '''+fullargs+'''
  have original := sourceUfCapture_savedRowsDomain reads capture
  constructor
  · intro rows selection
    have capturedRows := original.1 rows selection
    exact ⟨capturedRows.1,fun row member => (frames.2.2.2.2.1 rows selection row member).trans
      (capturedRows.2.1 row member),capturedRows.2.2⟩
  · intro rows selection
    have capturedRows := original.2 rows selection
    exact ⟨capturedRows.1,fun row member => (frames.2.2.2.2.2 rows selection row member).trans
      (capturedRows.2.1 row member),capturedRows.2.2⟩

'''
a=old.index('theorem sourceUfDryReject_restorePrefix_childrenNormalized');a=old.index('    {rows : List UfSavedRow}',a);b=old.index(' := by',a)
conclusion=old[a:b]
s+=sig.replace('sourceUfFallbackReject_restorePrefix_savedInputs','sourceUfFallbackReject_restoreChild_originalRows')+'\n'+conclusion+''' := by
  have frames := sourceUfFallbackReject_restorePrefix_savedRowFrames '''+fullargs+'''
  have domains := sourceUfFallbackReject_restorePrefix_rowsDomain '''+fullargs+'''
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have normalized := sourceUfOldRowsRestoreRun_normalized contents.children contents.dfs.children
    frames.1 frames.2.2.1 restore
  have domain := domains.1 (ufNormalizeSavedRows data.dfs.children rows) normalized.2
  have childOrder : data.childOrder = data.dfs.childOrder :=
    (Object.dictionary.inj (Option.some.inj (reads.children.symm.trans reads.dfs.childrenData.typed))).2
  have complete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder := by
    intro key nonempty
    rw [childOrder]
    apply reads.dfs.childKeysComplete key
    intro absent
    apply nonempty
    have empty := (reads.dfs.childrenData.absent key).mpr absent
    simpa only [snapshotStoredEntries,reads.children] using empty
  obtain ⟨entries,order,typed⟩ := sourceUfOldRowsRestore_entryDictionary restore
  have restoredRows := sourceUfInsertionRestore_oldRows (frames.1.trans contents.children) typed
    (sourceUfInsertionCapture_rowDictionariesSeparate reads capture).1 complete
    domain.1 domain.2.2 domain.2.1 normalized.1
  exact ⟨restoredRows.1.trans reads.children.symm,restoredRows.2.2⟩

end LNF.Reducible.DfsD3
'''
(f/'SourceUfFallbackRestoreRows.lean').write_text(s)
print('Created runtime-derived dictionary type and full failed-fallback child-row restoration batch.')
