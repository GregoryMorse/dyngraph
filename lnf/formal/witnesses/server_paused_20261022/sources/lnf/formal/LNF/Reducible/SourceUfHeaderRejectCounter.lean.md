import LNF.Reducible.SourceUfHeaderRejectInputs
import LNF.Reducible.SourceUfFallbackOriginalCounter
import LNF.Reducible.SourceUfDryCallForestReceiver

/-! Original rejection counter through the fixed-vertex preamble/DFS and
actual early-reject cleanup, complete helper and finish; no dry/fallback run. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfHeaderReject_originalCounterAndCompletion
    {before captured registered inserted probed cleaned restored final : OwnedHeap}
    {tuple : Nat}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {x y count : Int}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (selfOwned : before.owners self = some (.privateStorage token))
    (notFrame : token ≠ 0)
    (original : readAttribute before.heap (.reference self) "rejected_ops" = some (.integer count))
    {succCell predCell : Nat} {succValues predValues : List Int} {yReceiver : Value}
    (xRead : readSubscript before.heap (.reference successors) (.integer x) = some (.reference succCell))
    (yRead : readSubscript before.heap (.reference successors) (.integer y) = some yReceiver)
    (predRead : readSubscript before.heap (.reference predecessors) (.integer y) = some (.reference predCell))
    (succRow : before.heap succCell = some (.set (succValues.map Value.integer)))
    (predRow : before.heap predCell = some (.set (predValues.map Value.integer)))
    {hadSucc hadPred : Bool}
    (preamble : SourceUfInsertionPreambleRun self successors predecessors targets saved links x y before
      captured registered hadSucc hadPred)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted)
    (dfs : SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted probed)
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred probed cleaned)
    {childRows intervalRows : List UfSavedRow}
    (restore : SourceUfInsertionRestoreRun self tuple childRows intervalRows cleaned restored)
    {error : Bool} {completion : UfRejectCompletion}
    (finish : SourceUfRejectReturnRun self error restored final completion) :
    readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (count + 1)) ∧
    completion = (if error then .raisedIrreducible else .returnedFalse) := by
  have probedCounter := sourceUfInsertionPreamble_rejectedCounter storage predRegistry selfOwned notFrame original
    xRead yRead predRead succRow predRow preamble edge dfs
  obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType probedCounter.1
  have cleanupFrame := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ typed trivial
  have cleanedField : readAttribute cleaned.heap (.reference self) "rejected_ops" = some (.integer count) := by
    simpa only [readAttribute,cleanupFrame] using probedCounter.1
  have restoredField := sourceUfInsertionRestore_counterFrame cleanedField restore
  obtain ⟨actual,actualRead,finalRead⟩ := (sourceUfRejectReturn_counterAndCompletion finish).2
  have same : actual = count := Value.integer.inj (Option.some.inj (actualRead.symm.trans restoredField))
  exact ⟨by simpa only [same] using finalRead,(sourceUfRejectReturn_counterAndCompletion finish).1⟩

end LNF.Reducible.DfsD3
