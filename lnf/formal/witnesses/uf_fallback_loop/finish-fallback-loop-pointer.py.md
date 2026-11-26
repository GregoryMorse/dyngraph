from pathlib import Path
p=Path('/tmp/create-fallback-loop-dfs.py');s=p.read_text()
a=s.index("body=body[:a]+'''");b=s.index("# Prefer actual",a)
s=s[:a]+'''body=body[:a]+\'''  have context := caller_context storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs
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
\'''+body[z:]
receiver=(f/'SourceUfFallbackForestReceiver.lean').read_text()
private=receiver[receiver.index('private theorem assign_set'):receiver.index('theorem sourceUfFallbackReject_restoreDfs_forestReceiver')]
body=private+'\\n'+header.replace('sourceUfFallbackReject_restoreLoop_state','sourceUfFallbackReject_restoreLoop_treePointerFrame')+suffix+' := by\\n'+body
''' + s[b:]
s=s.replace("header.replace('sourceUfFallbackReject_restoreLoop_state','sourceUfFallbackReject_restoreLoop_treePointerFrame')+suffix+' := by\\n'+body)","body)")
p.write_text(s)
