module

public import LNF.Reducible.SourceUfCandidateDfsArguments

public section

/-! Complete normal dry ESCAPE observations with actual source argument and receiver bindings.
    Original constructor/history domains, other rejection paths and physical refinement remain explicit gaps. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfReject_dryEscape_boundObservations {before captured registered inserted probed final : OwnedHeap}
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
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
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
    (notFrame : token ≠ 0)
    {count : Int}
    (originalCounter : readAttribute before.heap (.reference self) "rejected_ops" = some (.integer count))
    (succField : readAttribute before.heap (.reference self) "succ" = some (.reference successors))
    (predField : readAttribute before.heap (.reference self) "pred" = some (.reference predecessors))
    {error : Bool} {completion : UfRejectCompletion}
    (rejection : SourceUfDryEscapeRejectRun self successors predecessors targets saved x y
      hadSucc hadPred error probed final completion) :
    (UfRollbackSnapshotObservations before.heap final.heap self successors predecessors targets data ∧
    completion = (if error then .raisedIrreducible else .returnedFalse) ∧
    readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (count + 1))) ∧
    (readAttribute inserted.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute inserted.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute inserted.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) ∧
    readAttribute inserted.heap (.reference self) "succ" = some (.reference successors)) ∧
    ((∃ middle successor predecessor,
      readAttribute registered.heap (.reference self) "succ" = some (.reference successors) ∧
      readSubscript registered.heap (.reference successors) (.integer x) = some successor ∧
      SourceNativeGraphSetRun .add registered.heap successor y middle ∧
      readAttribute middle (.reference self) "pred" = some (.reference predecessors) ∧
      readSubscript middle (.reference predecessors) (.integer y) = some predecessor ∧
      SourceNativeGraphSetRun .add middle predecessor x inserted.heap) ∧
    ∃ (dryAfter cleaned restored cleanupMiddle : OwnedHeap) (body : Nat)
      (childRows intervalRows : List UfSavedRow),
      SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter .escape body ∧
      readAttribute dryAfter.heap (.reference self) "succ" = some (.reference successors) ∧
      SourceUfRejectDiscardRun successors x y hadSucc dryAfter cleanupMiddle ∧
      readAttribute cleanupMiddle.heap (.reference self) "pred" = some (.reference predecessors) ∧
      SourceUfRejectDiscardRun predecessors y x hadPred cleanupMiddle cleaned ∧
      SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned restored ∧
      SourceUfRejectReturnRun self error restored final completion ∧
      readAttribute final.heap (.reference self) "succ" = some (.reference successors) ∧
      readAttribute final.heap (.reference self) "pred" = some (.reference predecessors)) := by
  have observations := sourceUfReject_dryEscape_completeObservations storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned
    reads items xRead yRead predRead succRow predRow preamble edge dfs lpOwned forestComplete notFrame originalCounter rejection
  have arguments := sourceUfInsertionPreamble_candidateDfsArguments storage predRegistry succField
    xRead yRead predRead succRow predRow preamble edge
  have receivers := sourceUfReject_dryEscape_actualReceiverCalls storage predRegistry selfOwned notFrame succField predField
    xRead yRead predRead succRow predRow preamble edge dfs rejection
  exact ⟨observations,arguments,receivers⟩

end LNF.Reducible.DfsD3
