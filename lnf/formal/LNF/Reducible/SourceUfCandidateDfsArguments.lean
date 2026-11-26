module

public import LNF.Reducible.SourceUfRejectActualReceivers

public section

/-! Actual candidate DFS argument reads derived from capture and native edit. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfInsertionPreamble_candidateDfsArguments
    {before captured registered inserted : OwnedHeap}
    {self successors predecessors : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {x y : Int}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (succField : readAttribute before.heap (.reference self) "succ" = some (.reference successors))
    {succCell predCell : Nat} {succValues predValues : List Int} {yReceiver : Value}
    (xRead : readSubscript before.heap (.reference successors) (.integer x) = some (.reference succCell))
    (yRead : readSubscript before.heap (.reference successors) (.integer y) = some yReceiver)
    (predRead : readSubscript before.heap (.reference predecessors) (.integer y) = some (.reference predCell))
    (succRow : before.heap succCell = some (.set (succValues.map Value.integer)))
    (predRow : before.heap predCell = some (.set (predValues.map Value.integer)))
    {hadSucc hadPred : Bool}
    (preamble : SourceUfInsertionPreambleRun self successors predecessors targets saved links x y before
      captured registered hadSucc hadPred)
    (edge : SourceCallerEdgeRun .add successors predecessors x y registered inserted) :
    readAttribute inserted.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute inserted.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute inserted.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) ∧
    readAttribute inserted.heap (.reference self) "succ" = some (.reference successors) := by
  obtain ⟨succEntries,succOrder,succTyped⟩ := storage.graph.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := predRegistry.typed
  have guards := sourceUfReject_fixedVertex_guardBinding succTyped predTyped xRead yRead predRead succRow predRow preamble
  cases preamble with
  | preamble capture successor predecessor registration =>
    have identity := guards.2.1
    subst registered
    have capturedFrame := sourceUfInsertionCapture_existingFrame capture
    have original :
        readAttribute before.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
        readAttribute before.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
        readAttribute before.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) := by
      cases capture with
      | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
        exact ⟨treeRead,intRead,revRead⟩
    obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType original.1
    have captureFrame := capturedFrame _ _ typed
    have edgeFrame := sourceCallerEdgeRun_nonSetFrame edge _ _ (captureFrame.trans typed) trivial
    have fields : ∀ name, readAttribute inserted.heap (.reference self) name = readAttribute before.heap (.reference self) name := by
      intro name
      simp only [readAttribute,edgeFrame,captureFrame]
    exact ⟨(fields "dfs_tree").trans original.1,
      (fields "dfs_int").trans original.2.1,
      (fields "dfs_revint").trans original.2.2,(fields "succ").trans succField⟩

end LNF.Reducible.DfsD3
