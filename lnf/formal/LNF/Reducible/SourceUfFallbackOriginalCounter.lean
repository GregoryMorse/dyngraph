module

public import LNF.Reducible.SourceUfFallbackRejectCounter

public section

/-! Original rejected_ops through fixed-vertex preamble and actual failing
fallback/helper/tail. Actual counter reads follow native phase frames; the
original BEFORE caller role excludes DFS scratch frame. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfInsertionPreamble_rejectedCounter
    {before captured registered inserted probed : OwnedHeap}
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
    : readAttribute probed.heap (.reference self) "rejected_ops" = some (.integer count) ∧
      CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors ∧
      probed.owners self = some (.privateStorage token) := by
  obtain ⟨succEntries,succOrder,succTyped⟩ := storage.graph.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := predRegistry.typed
  have guards := sourceUfReject_fixedVertex_guardBinding succTyped predTyped xRead yRead predRead succRow predRow preamble
  cases preamble with
  | preamble capture successor predecessor registration =>
    have identity := guards.2.1
    subst registered
    obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType original
    have captureFrame := sourceUfInsertionCapture_existingFrame capture _ _ typed
    have capturedTyped := captureFrame.trans typed
    have history := sourceUfInsertionCapture_history storage capture
    have capturedOwned := maintainedHistory_oldOwners storage history self _ selfOwned
    have capturedStorage : CallerGraphStorage captured targets.tree targets.children targets.intervals targets.reverse successors predecessors :=
      ⟨(maintainedHistory_projection storage history).core,
        (maintainedHistory_projection storage history).graph,
        (maintainedHistory_projection (⟨storage.core,predRegistry⟩ : MaintainedBackendStorage before
          targets.tree targets.children targets.intervals targets.reverse predecessors)
          (sourceUfInsertionCapture_history ⟨storage.core,predRegistry⟩ capture)).graph⟩
    have edgeFrame := sourceCallerEdgeRun_nonSetFrame edge _ _ capturedTyped trivial
    have insertedOwned : inserted.owners self = some (.privateStorage token) := by
      simpa only [sourceCallerEdgeRun_owners edge] using capturedOwned
    have dfsFrame := sourceCallerInsertionDfsRun_observerAttributeFrame
      (sourceCallerEdgeRun_storage capturedStorage edge) (edgeFrame.trans capturedTyped) insertedOwned
      (by simpa only [privateFrameRole,ne_eq,StorageRole.privateStorage.injEq] using notFrame) dfs
    have probedField : readAttribute probed.heap (.reference self) "rejected_ops" = some (.integer count) := by
      simpa only [readAttribute,dfsFrame,edgeFrame,captureFrame] using original
    exact ⟨probedField,(sourceCallerInsertionDfsRun_result (sourceCallerEdgeRun_storage capturedStorage edge) dfs).1,
      sourceCallerInsertionDfsRun_oldOwners (sourceCallerEdgeRun_storage capturedStorage edge) dfs _ _ insertedOwned⟩

theorem sourceUfFallbackReject_originalCounterAndCompletion
    {before captured registered inserted probed entered failed cleaned restored final : OwnedHeap}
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
    (increment : ownedTreeAttributeAssign probed self "fallback_ops" (.integer (fallbackCount + 1)) = some entered)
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
  exact sourceUfFallbackReject_counterAndCompletion probedCounter.2.1.core.live probedCounter.2.1.successors
    probedCounter.2.2 probedCounter.1 increment fallback cleanup restore finish

end LNF.Reducible.DfsD3
