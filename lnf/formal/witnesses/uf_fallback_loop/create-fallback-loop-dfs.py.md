from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');d=(f/'SourceUfDryRejectWholeHelper.lean').read_text()
s=(f/'SourceUfFallbackLoopState.lean').read_text();header=s[s.index('theorem '):s.index(' :\n    final.heap')]
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different'
chron='capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup'
old='capture registration edge dfs dry cleanup'
selected='prefixRun childSelection intervalSelection childComplete intervalComplete childRestore'
new='prefixRun childRestore'
def block(name):
 a=d.index('private theorem sourceUfDryRejectWholeSelected_'+name);b=d.index('\nprivate theorem ',a+20);return d[a:b]
def module(name,imports,body):
 (f/(name+'.lean')).write_text('\n'.join('import LNF.Reducible.'+x for x in imports)+'\n\n/-! Preserve restored DFS observations through the actual fallback loop suffix.\nThe original native BEFORE domain and actual source transitions are explicit. -/\nset_option autoImplicit false\nnamespace LNF.Reducible.DfsD3\nopen ReducibleFlow.Formal\n\n'+body+'\nend LNF.Reducible.DfsD3\n')
b=block('restoreLoop_treePointerFrame');a=b.index('\n    {name : String}');suffix=b[a:b.index(' := by')]
body=b[b.index('  have caller :='):];a=body.index('  have dryFrame :=');z=body.index('  have prefixFrame :=',a)
body=body[:a]+'''  have context := caller_context storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs
  have treeDifferent : targets.tree ≠ self := by
    intro same
    have owned := context.2.1.core.fields.owned
    rw [same,context.2.2.1] at owned
    cases owned
  have enteredTree : entered.owners targets.tree = some .treeAttributes := by
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using context.2.1.core.fields.owned
  have enteredCaller : entered.owners self = some (.privateStorage token) := by
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using context.2.2.1
  have counterFrame := ufAttributeAssign_other treeDifferent fallbackWrite
  have enteredField : readAttribute entered.heap (.reference targets.tree) name = some (.reference target) := by
    simpa only [readAttribute,counterFrame] using probedField
  obtain ⟨enteredEntries,enteredOrder,enteredTyped⟩ := ufReadAttribute_beforeType enteredField
  have fallbackFrame := sourceUfFallbackFailure_existingAttributeFrame
    (ownedTreeAttributeAssign_live context.2.1.core.live fallbackWrite)
    (assign_graph context.2.1.successors fallbackWrite) enteredTyped enteredTree treeDifferent enteredCaller fallback
  have failedField : readAttribute failed.heap (.reference targets.tree) name = some (.reference target) := by
    simpa only [readAttribute,fallbackFrame.1] using enteredField
  obtain ⟨cleanAttrs,cleanOrder,cleanTyped⟩ := ufReadAttribute_beforeType failedField
  have cleanHeap := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ cleanTyped (by trivial)
  have cleanFrame : readAttribute cleaned.heap (.reference targets.tree) name = some (.reference target) := by
    simpa only [readAttribute,cleanHeap] using failedField
'''+body[z:]
receiver=(f/'SourceUfFallbackForestReceiver.lean').read_text()
private=receiver[receiver.index('private theorem assign_set'):receiver.index('theorem sourceUfFallbackReject_restoreDfs_forestReceiver')]
body=private+'\n'+header.replace('sourceUfFallbackReject_restoreLoop_state','sourceUfFallbackReject_restoreLoop_treePointerFrame')+suffix+' := by\n'+body
body=body.replace('readAttribute after.heap','readAttribute afterReverse.heap')
# Prefer actual failed fallback existing-attribute frame with probed tree owner derived from native caller saved frames; inspect owner root separately.
module('SourceUfFallbackLoopPointer',['SourceUfFallbackLoopState'],body)
# DFS fields body can use pred/root/level receiver equality derived directly from forest restored values and original pointer frame root.
b=block('restoreLoop_dfsFields');conclusion=b[b.index(' :\n    UfDfsAuxiliaryRestored'):b.index(' := by')]
body=b[b.index('  have dfsResult :='):]
body=body.replace('sourceUfDryRejectWholeSelected_restoreDfs_forestLinks_dfsFields','sourceUfFallbackReject_restoreForest_dfsFields').replace('sourceUfDryRejectWholeSelected_restoreLoop_state','sourceUfFallbackReject_restoreLoop_state').replace('sourceUfDryRejectWholeSelected_restoreLoop_treePointerFrame','sourceUfFallbackReject_restoreLoop_treePointerFrame').replace('sourceUfCaller_dryRejectCleanup_savedInputs','sourceUfCaller_registrationDfsFallbackReject_savedInputs').replace(old,chron).replace(selected,new)
module('SourceUfFallbackLoopDfs',['SourceUfFallbackLoopPointer','SourceUfLoopDfsFrames'],header.replace('sourceUfFallbackReject_restoreLoop_state','sourceUfFallbackReject_restoreLoop_dfsFields')+conclusion+' := by\n'+body)
