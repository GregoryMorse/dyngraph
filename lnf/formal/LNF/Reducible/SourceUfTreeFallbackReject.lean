module

public import LNF.Reducible.SourceUfFallbackSnapshotObservations
import LNF.Reducible.SourceUfFallbackOriginalCounter

public section

/-! Concrete prepared tree-edge fallback rejection. The first caller guard is
false, actual dfs_tree/pred reads select fallback, its counter and cost reads
precede the actual failing rebuild, and ValueError routes to the shared reject
helper. Fixed registered vertices only: registration cleanup is empty. FOREIGN
fallback, other failures, native legal-history domains and totality are separate.
No successful-rebuild suffix executes on this caught exception path. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfTreeFallbackRejectRun (layout : TreeConstructorLayout)
    (self successors predecessors : Nat) (targets : UfInsertionTargets) (saved : UfInsertionSaved)
    (sources allsources stack visited intervals reverse parents types lp forest : Nat)
    (x y : Int) (hadSucc hadPred error : Bool) (before : OwnedHeap) :
    OwnedHeap → UfRejectCompletion → Prop where
  | caught {entered failed cleaned restored final : OwnedHeap}
      {fallbackCount cost : Int} {childRows intervalRows : List UfSavedRow}
      {completion : UfRejectCompletion}
      (different : x ≠ y)
      (tree : readAttribute before.heap (.reference self) "dfs_tree" = some (.reference targets.tree))
      (parent : sourceTreeParentRead before.heap (.reference targets.tree) (.integer y) = some (.integer x))
      (counter : readAttribute before.heap (.reference self) "fallback_ops" = some (.integer fallbackCount))
      (increment : ownedTreeAttributeAssign before self "fallback_ops" (.integer (fallbackCount + 1)) = some entered)
      (costRead : readAttribute entered.heap (.reference self) "last_size" = some (.integer cost))
      (failure : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
        intervals reverse parents types lp forest none entered failed)
      (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred failed cleaned)
      (restore : SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned restored)
      (finish : SourceUfRejectReturnRun self error restored final completion) :
      SourceUfTreeFallbackRejectRun layout self successors predecessors targets saved
        sources allsources stack visited intervals reverse parents types lp forest
        x y hadSucc hadPred error before final completion

theorem sourceUfFallbackReject_dispatchBinding {before captured registered inserted probed final : OwnedHeap}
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
    (branch : SourceUfTreeFallbackRejectRun layout self successors predecessors targets saved
      sources allsources stack visited intervals reverse parents types lp forest
      x y hadSucc hadPred error probed final completion) :
    UfRollbackSnapshotObservations before.heap final.heap self successors predecessors targets data ∧
    readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (rejected + 1)) ∧
    completion = (if error then .raisedIrreducible else .returnedFalse) := by
  cases branch with
  | caught nonSelf tree parent counter increment costRead failure cleanup restore finish =>
    have observed := sourceUfFallbackReject_return_snapshotObservations storage predRegistry parentOwned typeOwned
      selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
      forestOwned reads items xRead yRead predRead succRow predRow preamble edge dfs counter increment costRead
      failure cleanup lpOwned forestComplete restore finish
    have counted := sourceUfFallbackReject_originalCounterAndCompletion storage predRegistry selfOwned notFrame original
      xRead yRead predRead succRow predRow preamble edge dfs increment failure cleanup restore finish
    exact ⟨observed.1,counted⟩

end LNF.Reducible.DfsD3
