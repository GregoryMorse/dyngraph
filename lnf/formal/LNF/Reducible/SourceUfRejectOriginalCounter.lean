module

public import LNF.Reducible.SourceUfEscapeReject
import LNF.Reducible.SourceUfLoopFrames

public section

/-! Original rejected_ops conservation through the fixed-vertex ESCAPE path.
    The ordinary BEFORE self role excludes the DFS scratch frame. No AFTER
    counter read/equality is assumed; all reads follow actual phase frames. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfInsertionRestore_counterFrame {before after : OwnedHeap} {self tuple : Nat}
    {childRows intervalRows : List UfSavedRow} {count : Int}
    (field : readAttribute before.heap (.reference self) "rejected_ops" = some (.integer count))
    (run : SourceUfInsertionRestoreRun self tuple childRows intervalRows before after) :
    readAttribute after.heap (.reference self) "rejected_ops" = some (.integer count) := by
  cases run with
  | @restore outer tree ints rev snap childOld intervalOld childTarget snapshot prefixState slicedState childState interState rowState reverseState forestAfter final outerUnpack treeLocal intsLocal revLocal snapLocal childLocal intervalLocal innerUnpack prefixRun childSlices childField childDictionary interleave intervalRestore reverseRestore forestRun loopRun =>
    have prefixField := (sourceUfPrefix_namedFieldFrame (address := self)
      (name := "rejected_ops") (by decide) (by decide) (by decide) prefixRun).trans field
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
    have reverseField : readAttribute reverseState.heap (.reference self) "rejected_ops" = some (.integer count) := by
      simpa only [readAttribute,reverseFrame,intervalFrame,interFrame,childFrame,sliceFrame] using prefixField
    have forestField : readAttribute forestAfter.heap (.reference self) "rejected_ops" = some (.integer count) := by
      cases forestRun with
      | @restore lp forest source list bound restored forestAfter lpLocal forestLocal linksLocal lpWrite forestRead forestRestore linksRestore =>
        have boundField := (ufAttributeAssign_namedFieldFrame (address := self)
          (by decide : "rejected_ops" ≠ "lp") lpWrite).trans reverseField
        obtain ⟨boundAttrs,boundOrder,boundTyped⟩ := ufReadAttribute_beforeType boundField
        have forestFrame := sourceShallowRestore_attributeFrame boundTyped forestRestore
        have restoredField : readAttribute restored.heap (.reference self) "rejected_ops" = some (.integer count) := by
          simpa only [readAttribute,forestFrame] using boundField
        cases linksRestore with
        | restore iteration loop =>
          exact (sourceUfRestoreValuesLoop_namedFieldFrame (address := self)
            (by decide) (by decide) loop).trans restoredField
    obtain ⟨forestAttrs,forestOrder,forestTyped⟩ := ufReadAttribute_beforeType forestField
    exact (sourceUfLoopRestore_namedFieldFrame forestTyped (by decide) (by decide)
      (by decide) (by decide) (by decide) loopRun).trans forestField

theorem sourceUfReject_dryEscape_originalCounter
    {before captured registered inserted probed final : OwnedHeap}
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
    {error : Bool} {completion : UfRejectCompletion}
    (rejection : SourceUfDryEscapeRejectRun self successors predecessors targets saved x y
      hadSucc hadPred error probed final completion) :
    readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (count + 1)) := by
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
    cases rejection with
    | @escape dryAfter cleaned restored after body childRows intervalRows completion dry cleanup restore finish =>
      have dryField := sourceUfDryCall_namedField (by decide : "rejected_ops" ≠ "parent") probedField dry
      obtain ⟨dryAttrs,dryOrder,dryTyped⟩ := ufReadAttribute_beforeType dryField
      have cleanupFrame := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ dryTyped trivial
      have cleanedField : readAttribute cleaned.heap (.reference self) "rejected_ops" = some (.integer count) := by
        simpa only [readAttribute,cleanupFrame] using dryField
      have restoredField := sourceUfInsertionRestore_counterFrame cleanedField restore
      obtain ⟨actual,actualRead,finalRead⟩ := (sourceUfRejectReturn_counterAndCompletion finish).2
      have same : actual = count := by simpa only [Option.some.injEq,Value.integer.injEq] using actualRead.symm.trans restoredField
      simpa only [same] using finalRead

end LNF.Reducible.DfsD3
