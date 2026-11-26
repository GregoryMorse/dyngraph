from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
prior=(f/'SourceUfFallbackRestoreRows.lean').read_text()
private=prior[prior.index('private theorem assign_set'):prior.index('theorem sourceUfFallbackReject_restorePrefix_savedRowFrames')]
cap=(f/'SourceUfDryRejectWholeHelper.lean').read_text(); cap=cap[cap.index('private theorem capture_childReceiver'):cap.index('theorem sourceUfDryReject_restoreHelper_observations')]; cap=cap[:cap.index('\n\n',cap.index(':= by'))] if False else cap
# Copy only the finite native capture projection.
a=cap.index('private theorem capture_childReceiver'); b=cap.index('\n\n',cap.index(':= by',a)); cap=cap[a:b]+'\n\n'
header=prior[prior.index('theorem sourceUfFallbackReject_restorePrefix_savedRowFrames'):prior.index(' :\n    after.heap saved.childRows',prior.index('theorem sourceUfFallbackReject_restorePrefix_savedRowFrames'))]
header=header.replace('sourceUfFallbackReject_restorePrefix_savedRowFrames','sourceUfFallbackReject_restoreChild_receiver').replace('(forestOwned :','(lpOwned : before.owners targets.lp = some (.privateStorage 71))\n    (forestOwned :')
text='''import LNF.Reducible.SourceRebuildOldTreeAttributes
import LNF.Reducible.SourceUfFallbackRestoreRows
import LNF.Reducible.SourceUfTreeReceiver

/-! Actual fallback receiver binding. The original tree field is derived from
    capture, preserved through registration/DFS/counter/failed rebuild/cleanup,
    then read after actual helper-prefix and child-row slice execution. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

'''+private+cap+'''theorem sourceUfFallbackFailure_oldTreeAttributeFrame {before after : OwnedHeap}
    {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest address token : Nat}
    {mode : Option Nat} {entries : String → Option Value} {order : List String}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (typed : before.heap address = some (.attributes entries order))
    (owned : before.owners address = some .treeAttributes)
    (callerOwned : before.owners self = some (.privateStorage token))
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse
      parents types lp forest mode before after) :
    after.heap address = before.heap address ∧ after.owners address = some .treeAttributes := by
  cases run with
  | failure dfs evaluated sweep =>
    have first := sourceUfRebuild_oldTreeAttributeFrame live registry typed owned callerOwned dfs
    have storage := sourceUfRebuild_dfsStorage live registry callerOwned dfs
    have memory := (sourceUfSweep_traversalMemory storage.1.core.live sweep).1
    exact ⟨(memory.objects _ _ (first.1.trans typed)).trans first.1,
      memory.owners _ _ (first.2.trans owned)⟩

'''+header+'''
    {sliced : OwnedHeap} {rows : List UfSavedRow} {childTarget : Nat}
    (slices : SourceUfSavedRowsRestoreRun saved.childRows saved.dfs.children rows after sliced)
    (field : readAttribute sliced.heap (.reference targets.tree) "succ" = some (.reference childTarget)) :
    childTarget = targets.children := by
  have caller := caller_context storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration edge dfs
  have callerFrame := sourceUfCaller_registrationDfs_treeAttributeFrame storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    lpOwned forestOwned reads items capture registration edge dfs
  have original := capture_childReceiver capture
  have probedChild : readAttribute probed.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,callerFrame] using original
  have treeOwned := caller.2.1.core.fields.owned
  have separate : targets.tree ≠ self := storage_roles_separate _ _ _ _ _ treeOwned caller.2.2 (by simp)
  have actual := ownedTreeAttributeAssign_heapRun fallbackWrite
  have counterFrame : entered.heap targets.tree = probed.heap targets.tree := by
    obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType _fallbackRead
    exact treeAttributeAssign_other typed actual separate
  have enteredChild : readAttribute entered.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,counterFrame] using probedChild
  obtain ⟨entries,fieldOrder,enteredTyped⟩ := ufReadAttribute_beforeType enteredChild
  have enteredOwner : entered.owners targets.tree = some .treeAttributes := by
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using treeOwned
  have enteredCaller : entered.owners self = some (.privateStorage token) := by
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using caller.2.2
  have fallbackFrame := sourceUfFallbackFailure_oldTreeAttributeFrame
    (ownedTreeAttributeAssign_live caller.2.1.core.live fallbackWrite)
    (assign_graph caller.2.1.successors fallbackWrite) enteredTyped enteredOwner enteredCaller fallback
  have cleanFrame := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _
    (fallbackFrame.1.trans enteredTyped) (by trivial)
  have cleanChild : readAttribute cleaned.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,cleanFrame,fallbackFrame.1] using enteredChild
  have prefixChild := (sourceUfPrefix_namedFieldFrame (address := targets.tree)
    (by decide : "succ" ≠ "dfs_tree") (by decide : "succ" ≠ "dfs_int")
    (by decide : "succ" ≠ "dfs_revint") prefixRun).trans cleanChild
  obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType prefixChild
  have sliceFrame : sliced.heap targets.tree = after.heap targets.tree := by
    cases slices with
    | restore iteration keys loop => exact sourceUfSavedRowsRestoreLoop_attributeFrame typed loop
  have slicedChild : readAttribute sliced.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,sliceFrame] using prefixChild
  exact Value.reference.inj (Option.some.inj (field.symm.trans slicedChild))

end LNF.Reducible.DfsD3
'''
(f/'SourceUfFallbackChildReceiver.lean').write_text(text)
