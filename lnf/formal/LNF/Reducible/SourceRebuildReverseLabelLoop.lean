module

public import LNF.Reducible.SourceRebuildRootListFrames
import LNF.Reducible.SourceRebuildScopedScanPayloads
public import LNF.Reducible.SourceRebuildReverseNodeLabels

public section

/-! Actual finite native while derives decoded reverse-node labels
    using executed pending-row semantic provenance, without AFTER premises. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildWhile_reverseNodeLabels {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse allsources stack visited : Nat} {time finalTime : Int}
    {before after : OwnedHeap} {rootValues previous : List Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reverseType : ∃ entries keys, before.heap reverse = some (.dictionary entries keys))
    (labels : SourceReverseNodeReadDomain before.heap reverse layout.label)
    (reads : GraphInputReads before.heap layout none successors)
    (virtualLabel : layout.label none = 0)
    (rootOwned : before.owners allsources = some (.privateStorage 8))
    (roots : before.heap allsources = some (.array rootValues))
    (real : ∀ value ∈ rootValues, ∃ node : V, value = .integer (layout.label (some node)))
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (visitedTyped : before.heap visited = some (.set previous))
    (pending : SourceRebuildPendingStack before stack rows)
    (semantic : SourceRebuildSemanticPendingRows before layout allsources rows)
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildWhileRun tree children intervals reverse layout.dictionary allsources stack visited none
      time before finalTime after) :
    SourceReverseNodeReadDomain after.heap reverse layout.label := by
  induction run generalizing previous rows with
  | done guard => exact labels
  | @step before prepared iterated after popped tuple pre nextPre size node time preparedTime nextTime finalTime
      length notEmpty pop nodeRead preRead prepare scan tail ih =>
    obtain ⟨priorRows,tupleAddress,decomposition,tupleEqual,poppedPending,poppedSemantic,poppedRow⟩ :=
      sourceRebuildSemanticPendingRows_pop pending semantic pop nodeRead preRead
    have mutation := rebuildArrayPop_mutation pop
    have poppedStorage := maintainedStorage_array storage mutation
    obtain ⟨reverseEntries,reverseKeys,reverseTyped⟩ := reverseType
    have reverseFrame := arrayMutation_dictionary _ _ mutation _ _ _ reverseTyped
    have poppedReverseType : ∃ entries keys, popped reverse = some (.dictionary entries keys) := ⟨reverseEntries,reverseKeys,reverseFrame.trans reverseTyped⟩
    have poppedLabels : SourceReverseNodeReadDomain popped reverse layout.label := by
      intro key value read
      exact labels key value (by simpa only [readSubscript,reverseFrame] using read)
    have poppedReads := arrayMutation_semanticGraphReads reads mutation
    have poppedVisited : popped visited = some (.set previous) :=
      (arrayMutation_setObjectFrame mutation visited previous visitedTyped).trans visitedTyped
    have rootSeparate := storage_roles_separate _ allsources stack (.privateStorage 8)
      privateStackRole rootOwned pending.owned (by decide)
    have poppedRoots := (callerArrayPop_addressFrame rootSeparate pop).trans roots
    obtain ⟨active,label,shape⟩ := poppedRow
    dsimp only at label shape
    rw [label] at prepare scan
    have prepareHistory := sourceRebuildPrepare_history poppedStorage prepare
    have preparedLabels := sourceRebuildPrepare_reverseNodeLabels poppedStorage poppedReverseType poppedLabels prepare
    have preparedReverseType := maintainedHistory_dictionaryType poppedReverseType prepareHistory
    have preparedStorage := maintainedHistory_projection poppedStorage prepareHistory
    have preparedReads := sourceRebuildPrepare_semanticGraphReads poppedStorage poppedReads visitedOwned prepare
    have preparedVisitedOwned := maintainedHistory_existingOwner poppedStorage visitedOwned prepareHistory
    obtain ⟨current,currentVisited,membership,clock⟩ := sourceRebuildPrepare_visitedMembership poppedVisited prepare
    obtain ⟨preparedRootOwned,preparedRoots⟩ := sourceRebuildPrepare_rootListFrame poppedStorage rootOwned poppedRoots prepare
    have preparedPending := sourceRebuildPendingStack_prepare poppedPending prepare
    have preparedSemantic := sourceRebuildSemanticPendingRows_prepare poppedSemantic prepare
    have preparedActive : ∃ address index, nextPre = .reference address ∧
        prepared.owners address = some (.privateStorage 11) ∧
        prepared.heap address = some (.array [sourceRebuildSemanticReceiver layout allsources active,.integer index]) := by
      rcases shape with none | ⟨address,index,equal,owned,typed⟩
      · rw [none] at prepare
        cases active with
        | none =>
          have rootPrepare := prepare
          rw [virtualLabel] at rootPrepare
          obtain ⟨clock,address,equal,typed,contents⟩ := sourceRebuildRootPrepare_realCursor poppedRoots rootPrepare
          obtain ⟨ownedAddress,receiver,index,ownedEqual,owned,ownedTyped⟩ :=
            sourceRebuildPendingCursor_prepare (Or.inl rfl) rootPrepare
          have same : ownedAddress = address := Value.reference.inj (ownedEqual.symm.trans equal)
          subst ownedAddress
          exact ⟨address,0,equal,owned,typed⟩
        | some entered =>
          obtain ⟨clock,address,equal,owned,typed,afterReads,inserted,debt⟩ :=
            sourceRebuildPendingSemanticFrontier_prepare poppedStorage poppedReads virtualLabel visitedOwned poppedVisited prepare
          exact ⟨address,0,equal,owned,typed⟩
      · rw [equal] at prepare
        have preparedEqual : nextPre = .reference address := by
          cases prepare with
          | fresh pending clock iterator => cases pending
          | resume initialized => rfl
        obtain ⟨preparedOwner,preparedTyped⟩ := sourceRebuildPrepare_existingCursorFrame (before := ⟨popped,before.owners⟩) owned typed prepare
        exact ⟨address,index,preparedEqual,preparedOwner,preparedTyped⟩
    obtain ⟨address,index,equal,cursorOwned,cursorTyped⟩ := preparedActive
    rw [equal] at scan
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have poppedHistory : MaintainedBackendHistory tree children intervals reverse layout.dictionary before ⟨popped,before.owners⟩ :=
      .array mutation (.done _)
    have first := maintainedHistory_attributeFrame attributeTyped poppedHistory
    dsimp only at first
    have second := maintainedHistory_attributeFrame (first.trans attributeTyped) prepareHistory
    dsimp only at second
    have preparedField : readAttribute prepared.heap (.reference tree) "succ" = some (.reference children) := by
      simpa only [readAttribute,second,first] using field
    have afterLabels := sourceRebuildScan_reverseNodeLabels preparedStorage preparedReverseType preparedLabels scan
    have scanResult : ∃ finalRows, SourceRebuildPendingStack iterated stack finalRows ∧
        SourceRebuildSemanticPendingRows iterated layout allsources finalRows ∧
        SourceReverseNodeReadDomain iterated.heap reverse layout.label := by
      cases active with
      | none =>
        have rootScan := scan
        rw [virtualLabel] at rootScan
        obtain ⟨shapeRows,shapePending,afterSemantic⟩ := sourceRebuildRootScan_semanticPendingRows
          preparedStorage preparedReads preparedRootOwned preparedRoots real preparedPending preparedSemantic cursorOwned cursorTyped
          preparedField scan
        exact ⟨shapeRows,shapePending,afterSemantic,afterLabels⟩
      | some entered =>
        obtain ⟨shapeRows,shapePending,afterSemantic⟩ := sourceRebuildScan_semanticPendingRows
          preparedStorage preparedReads preparedRootOwned preparedRoots preparedPending preparedSemantic cursorOwned cursorTyped
          preparedField scan
        exact ⟨shapeRows,shapePending,afterSemantic,afterLabels⟩
    obtain ⟨iteratedRows,iteratedPending,iteratedSemantic,iteratedLabels⟩ := scanResult
    have scanHistory := sourceRebuildScan_history preparedStorage scan
    have iteratedStorage := maintainedHistory_projection preparedStorage scanHistory
    have iteratedReads := sourceRebuildScan_semanticGraphReads preparedStorage preparedReads scan
    have iteratedVisitedOwned := maintainedHistory_existingOwner preparedStorage preparedVisitedOwned scanHistory
    have iteratedVisited := (sourceRebuildScan_visitedFrame scan visited current currentVisited).trans currentVisited
    obtain ⟨iteratedRootOwned,iteratedRoots⟩ := sourceRebuildScan_rootListFrame preparedStorage preparedRootOwned preparedRoots
      preparedPending.owned cursorOwned cursorTyped preparedField scan
    have third := maintainedHistory_attributeFrame (second.trans (first.trans attributeTyped)) scanHistory
    have iteratedReverseType := maintainedHistory_dictionaryType preparedReverseType scanHistory
    exact ih iteratedStorage iteratedReverseType iteratedLabels iteratedReads iteratedRootOwned iteratedRoots iteratedVisitedOwned iteratedVisited
      iteratedPending iteratedSemantic (by simpa only [readAttribute,third,second,first] using field)

end LNF.Reducible.DfsD3
