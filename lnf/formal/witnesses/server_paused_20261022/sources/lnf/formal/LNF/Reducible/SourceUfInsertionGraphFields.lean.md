import LNF.Reducible.SourceUfRejectGraphReceivers

/-! Native caller graph fields through actual fixed-vertex capture, edge and DFS. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfInsertionPreamble_graphFieldReads
    {before captured registered inserted probed : OwnedHeap}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink} {x y : Int} {target : Nat} {name : String}
    (selected : name = "succ" ∨ name = "pred")
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (selfOwned : before.owners self = some (.privateStorage token))
    (notFrame : token ≠ 0)
    (original : readAttribute before.heap (.reference self) name = some (.reference target))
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
    : readAttribute registered.heap (.reference self) name = some (.reference target) ∧
    readAttribute inserted.heap (.reference self) name = some (.reference target) ∧
    readAttribute probed.heap (.reference self) name = some (.reference target) ∧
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
    have probedField : readAttribute probed.heap (.reference self) name = some (.reference target) := by
      simpa only [readAttribute,dfsFrame,edgeFrame,captureFrame] using original
    exact ⟨by simpa only [readAttribute,captureFrame] using original,
      by simpa only [readAttribute,edgeFrame,captureFrame] using original,probedField,
      (sourceCallerInsertionDfsRun_result (sourceCallerEdgeRun_storage capturedStorage edge) dfs).1,
      sourceCallerInsertionDfsRun_oldOwners (sourceCallerEdgeRun_storage capturedStorage edge) dfs _ _ insertedOwned⟩

end LNF.Reducible.DfsD3
