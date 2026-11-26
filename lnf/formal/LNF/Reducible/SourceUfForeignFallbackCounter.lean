module

public import LNF.Reducible.SourceUfForeignFallbackInputs
import LNF.Reducible.SourceUfFallbackOriginalCounter
import LNF.Reducible.SourceUfDryCallForestReceiver

public section

/-! Original pre-call rejected_ops through actual FOREIGN dry-call, fallback
failure and complete reject tail. Other restored observations are separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfForeignFallbackReject_originalCounterAndCompletion
    {before captured registered inserted probed dryAfter entered failed cleaned restored final : OwnedHeap}
    {layout : TreeConstructorLayout}
    {sources allsources stack visited intervals reverse parents types lp forest tuple : Nat}
    {mode : Option Nat} {fallbackCount : Int}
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
    {body : Nat}
    (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter .foreign body)
    (increment : ownedTreeAttributeAssign dryAfter self "fallback_ops" (.integer (fallbackCount + 1)) = some entered)
    (fallback : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited intervals reverse parents types lp forest mode entered failed)
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned)
    {childRows intervalRows : List UfSavedRow}
    (restore : SourceUfInsertionRestoreRun self tuple childRows intervalRows cleaned restored)
    {error : Bool} {completion : UfRejectCompletion}
    (finish : SourceUfRejectReturnRun self error restored final completion) :
    readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (count + 1)) ∧
    completion = (if error then .raisedIrreducible else .returnedFalse) := by
  have probedCounter := sourceUfInsertionPreamble_rejectedCounter storage predRegistry selfOwned notFrame original
    xRead yRead predRead succRow predRow preamble edge dfs
  have current := sourceUfDryCall_storage probedCounter.2.1.core.live probedCounter.2.1.core.fields dry
  have graph := sourceUfDryCall_graphRegistry probedCounter.2.1.successors dry
  have currentCounter := sourceUfDryCall_namedField (by decide : "rejected_ops" ≠ "parent") probedCounter.1 dry
  exact sourceUfFallbackReject_counterAndCompletion current.1 graph.1
    (current.2.2 _ _ probedCounter.2.2) currentCounter increment fallback cleanup restore finish

end LNF.Reducible.DfsD3
