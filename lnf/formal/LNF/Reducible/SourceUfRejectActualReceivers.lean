module

public import LNF.Reducible.SourceUfRejectGraphReceivers

public section

/-! Both graph receivers bound on the same actual ESCAPE execution. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfReject_dryEscape_actualReceiverCalls
    {before captured registered inserted probed final : OwnedHeap}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {x y : Int}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (selfOwned : before.owners self = some (.privateStorage token))
    (notFrame : token ≠ 0)
    (succField : readAttribute before.heap (.reference self) "succ" = some (.reference successors))
    (predField : readAttribute before.heap (.reference self) "pred" = some (.reference predecessors))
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
    {error : Bool} {completion : UfRejectCompletion}
    (rejection : SourceUfDryEscapeRejectRun self successors predecessors targets saved x y
      hadSucc hadPred error probed final completion) :
    (∃ middle successor predecessor,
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
      readAttribute final.heap (.reference self) "pred" = some (.reference predecessors) := by
  have succBinding := sourceUfReject_dryEscape_graphReceiverBinding (Or.inl rfl)
    storage predRegistry selfOwned notFrame succField xRead yRead predRead succRow predRow preamble edge dfs rejection
  have predBinding := sourceUfReject_dryEscape_graphReceiverBinding (Or.inr rfl)
    storage predRegistry selfOwned notFrame predField xRead yRead predRead succRow predRow preamble edge dfs rejection
  refine ⟨sourceCallerEdge_graphReceiverEvaluations succBinding.1 predBinding.1 edge,?_⟩
  cases rejection with
  | @escape dryAfter cleaned restored after body childRows intervalRows completion dry cleanup restore finish =>
    have drySucc := sourceUfDryCall_namedField (by decide : "succ" ≠ "parent") succBinding.2.2.1 dry
    have dryPred := sourceUfDryCall_namedField (by decide : "pred" ≠ "parent") predBinding.2.2.1 dry
    obtain ⟨middle,succRead,successor,predRead,predecessor⟩ :=
      sourceUfRejectCleanup_graphReceiverEvaluations drySucc dryPred cleanup
    exact ⟨dryAfter,cleaned,restored,middle,body,childRows,intervalRows,dry,
      succRead,successor,predRead,predecessor,restore,finish,
      succBinding.2.2.2.1,predBinding.2.2.2.1⟩

end LNF.Reducible.DfsD3
