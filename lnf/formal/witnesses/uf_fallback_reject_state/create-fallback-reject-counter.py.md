from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');source=(f/'SourceUfFallbackForestReceiver.lean').read_text();a=source.index('private theorem assign_set');b=source.index('private theorem caller_context',a);private=source[a:b]
(f/'SourceUfFallbackRejectCounter.lean').write_text('''import LNF.Reducible.SourceUfFallbackCounterFrame

/-! Exact counter/return behavior from the probed caller state through actual
fallback increment, failure, cleanup, whole restore helper and reject tail.
Binding the original pre-call counter through caller preamble remains separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+private+'''theorem sourceUfFallbackReject_counterAndCompletion
    {probed entered failed cleaned restored final : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest token tuple : Nat}
    {x y rejected fallbackCount : Int} {mode : Option Nat}
    {hadSucc hadPred error : Bool} {completion : UfRejectCompletion}
    {childRows intervalRows : List UfSavedRow}
    (live : StorageLive probed) (registry : GraphCellRegistry probed graph)
    (owned : probed.owners self = some (.privateStorage token))
    (original : readAttribute probed.heap (.reference self) "rejected_ops" = some (.integer rejected))
    (increment : ownedTreeAttributeAssign probed self "fallback_ops" (.integer (fallbackCount + 1)) = some entered)
    (fallback : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse
      parents types lp forest mode entered failed)
    (cleanup : SourceUfRejectGraphCleanupRun graph pred x y hadSucc hadPred failed cleaned)
    (restore : SourceUfInsertionRestoreRun self tuple childRows intervalRows cleaned restored)
    (finish : SourceUfRejectReturnRun self error restored final completion) :
    readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (rejected + 1)) ∧
    completion = (if error then .raisedIrreducible else .returnedFalse) := by
  have enteredOwned : entered.owners self = some (.privateStorage token) := by
    simpa only [ownedTreeAttributeAssign_owners increment] using owned
  have enteredField := (ufAttributeAssign_namedFieldFrame (by decide : "rejected_ops" ≠ "fallback_ops") increment).trans original
  have failedField := (sourceUfFallbackFailure_callerNamedFieldFrame
    (ownedTreeAttributeAssign_live live increment) (assign_graph registry increment) enteredOwned
    (by decide : "rejected_ops" ≠ "dfs_tree") (by decide : "rejected_ops" ≠ "dfs_int")
    (by decide : "rejected_ops" ≠ "dfs_revint") fallback).trans enteredField
  obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType failedField
  have cleanupFrame := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ typed trivial
  have cleanedField : readAttribute cleaned.heap (.reference self) "rejected_ops" = some (.integer rejected) := by
    simpa only [readAttribute,cleanupFrame] using failedField
  have restoredField := sourceUfInsertionRestore_counterFrame cleanedField restore
  obtain ⟨actual,actualRead,finalRead⟩ := (sourceUfRejectReturn_counterAndCompletion finish).2
  have same : actual = rejected := Value.integer.inj (Option.some.inj (actualRead.symm.trans restoredField))
  exact ⟨by simpa only [same] using finalRead,(sourceUfRejectReturn_counterAndCompletion finish).1⟩

end LNF.Reducible.DfsD3
''')
