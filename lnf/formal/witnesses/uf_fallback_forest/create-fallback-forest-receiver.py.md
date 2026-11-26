from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceUfFallbackRestoreSequence.lean').read_text();header=s[s.index('theorem '):s.index(' :\n    afterReverse.heap targets.reverse')].replace('sourceUfFallbackReject_restoreRows_sequence','sourceUfFallbackReject_restoreDfs_forestReceiver')
header=header.replace('    (prefixRun :','    {outer : List Value}\n    (outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple cleaned outer)\n    (prefixRun :')
context=(f/'SourceUfFallbackChildEntry.lean').read_text();context=context[context.index('private theorem assign_set'):context.index('theorem sourceUfFallbackReject_restorePrefix_entryMemory')]
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different'
body=''' :
    outer[6]? = some (.reference targets.lp) ∧
    outer[7]? = some (.reference saved.forestValues) ∧
    outer[8]? = some (.reference saved.linksList) ∧
    readAttribute afterReverse.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
  have callerField := sourceUfCaller_registrationDfs_forestReceiver ARGS lpOwned forestOwned reads items capture registration edge dfs
  have caller := caller_context ARGS forestOwned reads items capture registration edge dfs
  have history := sourceUfInsertionCapture_history storage capture
  have capturedLp := maintainedHistory_oldOwners storage history _ _ lpOwned
  have probedLp := caller.2.2.2 _ _ capturedLp
  have enteredLp : entered.owners targets.lp = some (.privateStorage 71) := by
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using probedLp
  have enteredCaller : entered.owners self = some (.privateStorage token) := by
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using caller.2.2.1
  have counterFrame := ufAttributeAssign_other different fallbackWrite
  have enteredField : readAttribute entered.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
    simpa only [readAttribute,counterFrame] using callerField
  obtain ⟨enteredEntries,enteredOrder,enteredTyped⟩ := ufReadAttribute_beforeType enteredField
  have fallbackFrame := sourceUfFallbackFailure_existingAttributeFrame
    (ownedTreeAttributeAssign_live caller.2.1.core.live fallbackWrite)
    (assign_graph caller.2.1.successors fallbackWrite) enteredTyped enteredLp different enteredCaller fallback
  have failedField : readAttribute failed.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
    simpa only [readAttribute,fallbackFrame.1] using enteredField
  obtain ⟨cleanAttrs,cleanOrder,cleanTyped⟩ := ufReadAttribute_beforeType failedField
  have cleanHeap := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ cleanTyped (by trivial)
  have cleanField : readAttribute cleaned.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
    simpa only [readAttribute,cleanHeap] using failedField
  have prefixField := (sourceUfPrefix_namedFieldFrame (address := targets.lp) (name := "djs_forest")
    (by decide) (by decide) (by decide) prefixRun).trans cleanField
  obtain ⟨currentEntries,currentOrder,currentTyped⟩ := ufReadAttribute_beforeType prefixField
  have childFrame := sourceUfOldRowsRestore_attributeFrame currentTyped childRestore
  have interFrame := sourceUfInterleave_attributeFrame (childFrame.trans currentTyped) interleave
  have intervalFrame := sourceUfOldRowsRestore_attributeFrame (interFrame.trans (childFrame.trans currentTyped)) intervalRestore
  have reverseFrame := sourceShallowRestore_attributeFrame (intervalFrame.trans (interFrame.trans (childFrame.trans currentTyped))) reverseRestore
  have field : readAttribute afterReverse.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
    simpa only [readAttribute,reverseFrame,intervalFrame,interFrame,childFrame] using prefixField
  have inputs := sourceUfCaller_registrationDfsFallbackReject_savedInputs ARGS forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup
  cases outerUnpack with
  | unpack read length =>
    have equal := Object.array.inj (Option.some.inj (read.symm.trans inputs.2.2.2.2.1))
    exact ⟨by simp [equal,ufInsertionTupleValues],by simp [equal,ufInsertionTupleValues],
      by simp [equal,ufInsertionTupleValues],field⟩
'''.replace('ARGS',args)
(f/'SourceUfFallbackForestReceiver.lean').write_text('''import LNF.Reducible.SourceUfFallbackAttributeFrame

/-! Original lp/forest receiver and tuple fields at the actual failed-fallback
    reverse endpoint, derived through native caller history and attribute frames. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+context+header+body+'\nend LNF.Reducible.DfsD3\n')
