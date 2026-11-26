import LNF.Reducible.SourceUfInsertionRejectReceivers

/-! Actual edge/DFS arguments and shared reject receiver calls on the same execution. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfInsertionReject_graphReceiverReads {before captured registered inserted probed final : OwnedHeap}
    {layout : TreeConstructorLayout} {sources allsources stack visited intervals reverse parents types lp forest : Nat}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {x y : Int}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (selfOwned : before.owners self = some (.privateStorage token)) (notFrame : token ≠ 0)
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
    (branch : SourceUfInsertionRejectRun layout self successors predecessors targets saved
      sources allsources stack visited intervals reverse parents types lp forest
      x y hadSucc hadPred error probed final completion) :
    (readAttribute inserted.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
      readAttribute inserted.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
      readAttribute inserted.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) ∧
      readAttribute inserted.heap (.reference self) "succ" = some (.reference successors)) ∧
    (∃ middle successor predecessor,
      readAttribute registered.heap (.reference self) "succ" = some (.reference successors) ∧
      readSubscript registered.heap (.reference successors) (.integer x) = some successor ∧
      SourceNativeGraphSetRun .add registered.heap successor y middle ∧
      readAttribute middle (.reference self) "pred" = some (.reference predecessors) ∧
      readSubscript middle (.reference predecessors) (.integer y) = some predecessor ∧
      SourceNativeGraphSetRun .add middle predecessor x inserted.heap) ∧
    UfInsertionRejectReceiverCalls self successors predecessors saved.tuple x y hadSucc hadPred error final completion := by
  have succBinding := sourceUfInsertionPreamble_graphFieldReads (Or.inl rfl) storage predRegistry selfOwned notFrame
    succField xRead yRead predRead succRow predRow preamble edge dfs
  have predBinding := sourceUfInsertionPreamble_graphFieldReads (Or.inr rfl) storage predRegistry selfOwned notFrame
    predField xRead yRead predRead succRow predRow preamble edge dfs
  exact ⟨sourceUfInsertionPreamble_candidateDfsArguments storage predRegistry succField
      xRead yRead predRead succRow predRow preamble edge,
    sourceCallerEdge_graphReceiverEvaluations succBinding.1 predBinding.1 edge,
    sourceUfInsertionReject_branchReceiverCalls succBinding.2.2.2.1 succBinding.2.2.2.2
      succBinding.2.2.1 predBinding.2.2.1 branch⟩

end LNF.Reducible.DfsD3
