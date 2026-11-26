module

public import LNF.Reducible.SourceUfRejectOriginalObservations
import LNF.Reducible.SourceUfLoopReferences

public section

/-! Original graph receiver reads through actual fixed-vertex ESCAPE phases. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfInsertionRestore_graphPointerFrame {before after : OwnedHeap} {self tuple : Nat}
    {childRows intervalRows : List UfSavedRow} {target : Nat} {name : String}
    (selected : name = "succ" ∨ name = "pred")
    (field : readAttribute before.heap (.reference self) name = some (.reference target))
    (run : SourceUfInsertionRestoreRun self tuple childRows intervalRows before after) :
    readAttribute after.heap (.reference self) name = some (.reference target) := by
  cases run with
  | @restore outer tree ints rev snap childOld intervalOld childTarget snapshot prefixState slicedState childState interState rowState reverseState forestAfter final outerUnpack treeLocal intsLocal revLocal snapLocal childLocal intervalLocal innerUnpack prefixRun childSlices childField childDictionary interleave intervalRestore reverseRestore forestRun loopRun =>
    have prefixField := (sourceUfPrefix_namedFieldFrame (address := self)
      (name := name) (by rcases selected with rfl | rfl <;> decide) (by rcases selected with rfl | rfl <;> decide) (by rcases selected with rfl | rfl <;> decide) prefixRun).trans field
    obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType prefixField
    have sliceFrame : slicedState.heap self = prefixState.heap self := by
      cases childSlices with
      | restore iteration keys loop => exact sourceUfSavedRowsRestoreLoop_attributeFrame typed loop
    have childFrame := sourceShallowRestore_attributeFrame (sliceFrame.trans typed) childDictionary
    have interFrame := sourceUfInterleave_attributeFrame (childFrame.trans (sliceFrame.trans typed)) interleave
    have intervalFrame := sourceUfOldRowsRestore_attributeFrame
      (interFrame.trans (childFrame.trans (sliceFrame.trans typed))) intervalRestore
    have reverseFrame := sourceShallowRestore_attributeFrame
      (intervalFrame.trans (interFrame.trans (childFrame.trans (sliceFrame.trans typed)))) reverseRestore
    have reverseField : readAttribute reverseState.heap (.reference self) name = some (.reference target) := by
      simpa only [readAttribute,reverseFrame,intervalFrame,interFrame,childFrame,sliceFrame] using prefixField
    have forestField : readAttribute forestAfter.heap (.reference self) name = some (.reference target) := by
      cases forestRun with
      | @restore lp forest source list bound restored forestAfter lpLocal forestLocal linksLocal lpWrite forestRead forestRestore linksRestore =>
        exact sourceUfForestSuffix_pointerFrame reverseField
          (by rcases selected with rfl | rfl <;> decide)
          (by rcases selected with rfl | rfl <;> decide)
          (by rcases selected with rfl | rfl <;> decide) lpWrite forestRestore linksRestore
    exact sourceUfLoopRestore_pointerFrame forestField
      (by rcases selected with rfl | rfl <;> decide)
      (by rcases selected with rfl | rfl <;> decide)
      (by rcases selected with rfl | rfl <;> decide)
      (by rcases selected with rfl | rfl <;> decide)
      (by rcases selected with rfl | rfl <;> decide) loopRun

theorem sourceUfReject_dryEscape_graphReceiverBinding
    {before captured registered inserted probed final : OwnedHeap}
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
    {error : Bool} {completion : UfRejectCompletion}
    (rejection : SourceUfDryEscapeRejectRun self successors predecessors targets saved x y
      hadSucc hadPred error probed final completion) :
    readAttribute registered.heap (.reference self) name = some (.reference target) ∧
    readAttribute inserted.heap (.reference self) name = some (.reference target) ∧
    readAttribute probed.heap (.reference self) name = some (.reference target) ∧
    readAttribute final.heap (.reference self) name = some (.reference target) ∧
    ∃ (dryAfter cleaned restored : OwnedHeap) (body : Nat)
      (childRows intervalRows : List UfSavedRow),
      SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed dryAfter .escape body ∧
      SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned ∧
      SourceUfInsertionRestoreRun self saved.tuple childRows intervalRows cleaned restored ∧
      SourceUfRejectReturnRun self error restored final completion ∧
      readAttribute dryAfter.heap (.reference self) name = some (.reference target) ∧
      readAttribute cleaned.heap (.reference self) name = some (.reference target) ∧
      readAttribute restored.heap (.reference self) name = some (.reference target) := by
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
    cases rejection with
    | @escape dryAfter cleaned restored after body childRows intervalRows completion dry cleanup restore finish =>
      have dryField := sourceUfDryCall_namedField (by rcases selected with rfl | rfl <;> decide) probedField dry
      obtain ⟨dryAttrs,dryOrder,dryTyped⟩ := ufReadAttribute_beforeType dryField
      have cleanupFrame := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ dryTyped trivial
      have cleanedField : readAttribute cleaned.heap (.reference self) name = some (.reference target) := by
        simpa only [readAttribute,cleanupFrame] using dryField
      have restoredField := sourceUfInsertionRestore_graphPointerFrame selected cleanedField restore
      have finalField := ((sourceUfRejectReturn_frames finish).2.2.1 self name
        (by rcases selected with rfl | rfl <;> decide)).trans restoredField
      exact ⟨by simpa only [readAttribute,captureFrame] using original,
        by simpa only [readAttribute,edgeFrame,captureFrame] using original,
        probedField,finalField,_,_,_,_,_,_,dry,cleanup,restore,finish,dryField,cleanedField,restoredField⟩

/- The predecessor attribute is evaluated after the successor mutation. -/
theorem sourceCallerEdge_graphReceiverEvaluations
    {before after : OwnedHeap} {self succ pred : Nat} {x y : Int}
    (succField : readAttribute before.heap (.reference self) "succ" = some (.reference succ))
    (predField : readAttribute before.heap (.reference self) "pred" = some (.reference pred))
    (run : SourceCallerEdgeRun .add succ pred x y before after) :
    ∃ middle successor predecessor,
      readAttribute before.heap (.reference self) "succ" = some (.reference succ) ∧
      readSubscript before.heap (.reference succ) (.integer x) = some successor ∧
      SourceNativeGraphSetRun .add before.heap successor y middle ∧
      readAttribute middle (.reference self) "pred" = some (.reference pred) ∧
      readSubscript middle (.reference pred) (.integer y) = some predecessor ∧
      SourceNativeGraphSetRun .add middle predecessor x after.heap := by
  cases run with
  | edit successorRead successorCall predecessorRead predecessorCall =>
    obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType predField
    have frame := sourceNativeGraphSetRun_nonSetFrame successorCall _ _ typed trivial
    exact ⟨_,_,_,succField,successorRead,successorCall,
      by simpa only [readAttribute,frame] using predField,predecessorRead,predecessorCall⟩

theorem sourceUfRejectCleanup_graphReceiverEvaluations
    {before after : OwnedHeap} {self succ pred : Nat} {x y : Int} {hadSucc hadPred : Bool}
    (succField : readAttribute before.heap (.reference self) "succ" = some (.reference succ))
    (predField : readAttribute before.heap (.reference self) "pred" = some (.reference pred))
    (run : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred before after) :
    ∃ middle,
      readAttribute before.heap (.reference self) "succ" = some (.reference succ) ∧
      SourceUfRejectDiscardRun succ x y hadSucc before middle ∧
      readAttribute middle.heap (.reference self) "pred" = some (.reference pred) ∧
      SourceUfRejectDiscardRun pred y x hadPred middle after := by
  cases run with
  | @cleanup middle after successor predecessor =>
    have field : readAttribute middle.heap (.reference self) "pred" = some (.reference pred) := by
      cases successor with
      | skip => exact predField
      | discard read call =>
        obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType predField
        have frame := sourceNativeGraphSetRun_nonSetFrame call _ _ typed trivial
        simpa only [readAttribute,frame] using predField
    exact ⟨_,succField,successor,field,predecessor⟩

end LNF.Reducible.DfsD3
