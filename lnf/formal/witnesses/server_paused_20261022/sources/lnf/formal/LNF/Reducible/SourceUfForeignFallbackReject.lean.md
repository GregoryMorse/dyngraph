import LNF.Reducible.SourceUfForeignSnapshotObservations
import LNF.Reducible.SourceUfForeignFallbackCounter

/-! Concrete prepared FOREIGN fallback rejection. The actual dry-call dispatch
checks earlier guards, allocates {x}, and returns FOREIGN; fallback increments
its counter, reads cost, then the actual failing rebuild routes ValueError to
shared reject cleanup/restore/finish. Fixed registered vertices only.
Native legal-history domains, other exceptions and totality remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfForeignFallbackRejectRun (layout : TreeConstructorLayout)
    (self successors predecessors : Nat) (targets : UfInsertionTargets) (saved : UfInsertionSaved)
    (sources allsources stack visited intervals reverse parents types lp forest : Nat)
    (x y : Int) (hadSucc hadPred error : Bool) (before : OwnedHeap) :
    OwnedHeap → UfRejectCompletion → Prop where
  | caught {dryAfter entered failed cleaned restored final : OwnedHeap}
      {body : Nat}
      {fallbackCount cost : Int} {childRows intervalRows : List UfSavedRow}
      {completion : UfRejectCompletion}
      (dry : SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y before dryAfter .foreign body)
      (counter : readAttribute dryAfter.heap (.reference self) "fallback_ops" = some (.integer fallbackCount))
      (increment : ownedTreeAttributeAssign dryAfter self "fallback_ops" (.integer (fallbackCount + 1)) = some entered)
      (costRead : readAttribute entered.heap (.reference self) "last_size" = some (.integer cost))
      (failure : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
        intervals reverse parents types lp forest none entered failed)
      (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned)
      (restore : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned restored)
      (finish : SourceUfRejectReturnRun self error restored final completion) :
      SourceUfForeignFallbackRejectRun layout self successors predecessors targets saved
        sources allsources stack visited intervals reverse parents types lp forest
        x y hadSucc hadPred error before final completion

theorem sourceUfForeignFallbackReject_dispatchBinding {before captured registered inserted probed final : OwnedHeap}
    {layout : TreeConstructorLayout} {sources allsources stack visited intervals reverse parents types lp forest : Nat}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {data : UfInsertionPayload} {x y : Int}
    {parentRole typeRole : StorageRole} {attrs : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners targets.parents = some parentRole)
    (typeOwned : before.owners targets.types = some typeRole)
    (selfOwned : before.owners self = some (.privateStorage token))
    (parentAllowed : MaintainedAuxiliaryRole parentRole) (typeAllowed : MaintainedAuxiliaryRole typeRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole) (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6) (notFrame : token ≠ 0)
    {rejected : Int}
    (original : readAttribute before.heap (.reference self) "rejected_ops" = some (.integer rejected))
    (lpTyped : before.heap targets.lp = some (.attributes attrs order)) (different : targets.lp ≠ self)
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (reads : UfInsertionPayloadReads before.heap targets data)
    (items : ∀ key item, data.forest key = some (.reference item) → ∃ object, before.heap item = some object)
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
    (lpOwned : before.owners targets.lp = some (.privateStorage 71))
    (forestComplete : ∀ key, data.forest key ≠ none → key ∈ data.forestOrder)
    {error : Bool} {completion : UfRejectCompletion}
    (branch : SourceUfForeignFallbackRejectRun layout self successors predecessors targets saved
      sources allsources stack visited intervals reverse parents types lp forest
      x y hadSucc hadPred error probed final completion) :
    UfRollbackSnapshotObservations before.heap final.heap self successors predecessors targets data ∧
    readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (rejected + 1)) ∧
    completion = (if error then .raisedIrreducible else .returnedFalse) := by
  cases branch with
  | caught dry counter increment costRead failure cleanup restore finish =>
    have observed := sourceUfForeignFallbackReject_return_snapshotObservations storage predRegistry parentOwned typeOwned
      selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
      forestOwned reads items xRead yRead predRead succRow predRow preamble edge dfs dry counter increment costRead
      failure cleanup lpOwned forestComplete restore finish
    have counted := sourceUfForeignFallbackReject_originalCounterAndCompletion storage predRegistry selfOwned notFrame original
      xRead yRead predRead succRow predRow preamble edge dfs dry increment failure cleanup restore finish
    exact ⟨observed.1,counted⟩

end LNF.Reducible.DfsD3
