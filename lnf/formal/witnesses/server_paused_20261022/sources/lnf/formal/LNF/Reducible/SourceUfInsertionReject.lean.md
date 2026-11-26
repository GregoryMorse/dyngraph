import LNF.Reducible.SourceUfTreeFallbackReject
import LNF.Reducible.SourceUfHeaderRejectSnapshot
import LNF.Reducible.SourceUfForeignFallbackReject
import LNF.Reducible.SourceUfRejectOriginalCounter

/-! Prepared explicit rejection entries after actual insertion DFS. Every
constructor contains an executed source branch, including its guards and tail.
The common theorem derives original snapshot, original rejected_ops+1 and exact
completion under native BEFORE domains. This relation does not classify arbitrary
Python exceptions, prove execution totality or derive domains from legal history.
Native source binding separately inventories all explicit reject/fallback calls. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfInsertionRejectRun (layout : TreeConstructorLayout)
    (self successors predecessors : Nat) (targets : UfInsertionTargets) (saved : UfInsertionSaved)
    (sources allsources stack visited intervals reverse parents types lp forest : Nat)
    (x y : Int) (hadSucc hadPred error : Bool) (before : OwnedHeap) :
    OwnedHeap → UfRejectCompletion → Prop where
  | tree {after : OwnedHeap} {completion : UfRejectCompletion}
      (run : SourceUfTreeFallbackRejectRun layout self successors predecessors targets saved
        sources allsources stack visited intervals reverse parents types lp forest
        x y hadSucc hadPred error before after completion) :
      SourceUfInsertionRejectRun layout self successors predecessors targets saved
        sources allsources stack visited intervals reverse parents types lp forest
        x y hadSucc hadPred error before after completion
  | header {after : OwnedHeap} {completion : UfRejectCompletion}
      (run : SourceUfHeaderRejectRun self successors predecessors targets saved
        x y hadSucc hadPred error before after completion) :
      SourceUfInsertionRejectRun layout self successors predecessors targets saved
        sources allsources stack visited intervals reverse parents types lp forest
        x y hadSucc hadPred error before after completion
  | escape {after : OwnedHeap} {completion : UfRejectCompletion}
      (run : SourceUfDryEscapeRejectRun self successors predecessors targets saved
        x y hadSucc hadPred error before after completion) :
      SourceUfInsertionRejectRun layout self successors predecessors targets saved
        sources allsources stack visited intervals reverse parents types lp forest
        x y hadSucc hadPred error before after completion
  | foreign {after : OwnedHeap} {completion : UfRejectCompletion}
      (run : SourceUfForeignFallbackRejectRun layout self successors predecessors targets saved
        sources allsources stack visited intervals reverse parents types lp forest
        x y hadSucc hadPred error before after completion) :
      SourceUfInsertionRejectRun layout self successors predecessors targets saved
        sources allsources stack visited intervals reverse parents types lp forest
        x y hadSucc hadPred error before after completion

theorem sourceUfInsertionReject_dispatchCases {before captured registered inserted probed final : OwnedHeap}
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
    (branch : SourceUfInsertionRejectRun layout self successors predecessors targets saved
      sources allsources stack visited intervals reverse parents types lp forest
      x y hadSucc hadPred error probed final completion) :
    UfRollbackSnapshotObservations before.heap final.heap self successors predecessors targets data ∧
    readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (rejected + 1)) ∧
    completion = (if error then .raisedIrreducible else .returnedFalse) := by
  cases branch with
  | tree run =>
    exact sourceUfFallbackReject_dispatchBinding storage predRegistry parentOwned typeOwned selfOwned
      parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet notFrame original
      lpTyped different forestOwned reads items xRead yRead predRead succRow predRow preamble edge dfs
      lpOwned forestComplete run
  | header run =>
    exact sourceUfHeaderReject_dispatchBinding storage predRegistry parentOwned typeOwned selfOwned
      parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet notFrame original
      lpTyped different forestOwned reads items xRead yRead predRead succRow predRow preamble edge dfs
      lpOwned forestComplete run
  | escape run =>
    have snapshot := sourceUfReject_dryEscape_snapshotObservations storage predRegistry parentOwned typeOwned selfOwned
      parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
      forestOwned reads items xRead yRead predRead succRow predRow preamble edge dfs lpOwned forestComplete run
    have counter := sourceUfReject_dryEscape_originalCounter storage predRegistry selfOwned notFrame original
      xRead yRead predRead succRow predRow preamble edge dfs run
    exact ⟨snapshot.1,counter,snapshot.2.1⟩
  | foreign run =>
    exact sourceUfForeignFallbackReject_dispatchBinding storage predRegistry parentOwned typeOwned selfOwned
      parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet notFrame original
      lpTyped different forestOwned reads items xRead yRead predRead succRow predRow preamble edge dfs
      lpOwned forestComplete run

end LNF.Reducible.DfsD3
