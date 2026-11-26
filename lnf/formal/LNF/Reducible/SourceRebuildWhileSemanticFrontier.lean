module

public import LNF.Reducible.SourceRebuildRootListFrames

public section

/-! Actual finite native while induction carries semantic pending rows and
    frontier to its executed empty-stack guard. No AFTER oracle is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildWhile_semanticFrontier {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse allsources stack visited : Nat} {time finalTime : Int}
    {before after : OwnedHeap} {rootValues previous : List Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (reads : GraphInputReads before.heap layout none successors)
    (virtualLabel : layout.label none = 0)
    (rootOwned : before.owners allsources = some (.privateStorage 8))
    (roots : before.heap allsources = some (.array rootValues))
    (real : ∀ value ∈ rootValues, ∃ node : V, value = .integer (layout.label (some node)))
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (visitedTyped : before.heap visited = some (.set previous))
    (pending : SourceRebuildPendingStack before stack rows)
    (semantic : SourceRebuildSemanticPendingRows before layout allsources rows)
    (frontier : SourceRebuildSemanticFrontier before layout successors rootValues allsources visited rows)
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildWhileRun tree children intervals reverse layout.dictionary allsources stack visited none
      time before finalTime after) :
    SourceRebuildSemanticFrontier after layout successors rootValues allsources visited [] := by
  induction run generalizing previous rows with
  | done guard =>
    have length : rows.length = 0 := by simpa [sourceArrayLength,pending.contents] using guard
    have empty : rows = [] := by
      cases rows with
      | nil => rfl
      | cons head tail => simp at length
    simpa only [empty] using frontier
  | @step before prepared iterated after popped tuple pre nextPre size node time preparedTime nextTime finalTime
      length notEmpty pop nodeRead preRead prepare scan tail ih =>
    obtain ⟨priorRows,tupleAddress,decomposition,tupleEqual,poppedPending,poppedSemantic,poppedRow⟩ :=
      sourceRebuildSemanticPendingRows_pop pending semantic pop nodeRead preRead
    have mutation := rebuildArrayPop_mutation pop
    have poppedStorage := maintainedStorage_array storage mutation
    have poppedReads := arrayMutation_semanticGraphReads reads mutation
    have poppedVisited : popped visited = some (.set previous) :=
      (arrayMutation_setObjectFrame mutation visited previous visitedTyped).trans visitedTyped
    have rootSeparate := storage_roles_separate _ allsources stack (.privateStorage 8)
      privateStackRole rootOwned pending.owned (by decide)
    have poppedRoots := (callerArrayPop_addressFrame rootSeparate pop).trans roots
    have poppedFrontier : SourceRebuildSemanticFrontier ⟨popped,before.owners⟩ layout successors rootValues allsources visited
        (priorRows ++ [(tupleAddress,node,pre)]) := by
      have debtFrame := sourceRebuildSemanticPendingDebt_popFrame (layout := layout) (successors := successors)
        (rootValues := rootValues) (allsources := allsources) pending.owned visitedTyped pop
      intro parent present child member absent
      have oldPresent : nativeIntSetContains before.heap (.reference visited) (layout.label (some parent)) = some true := by
        simpa only [nativeIntSetContains,poppedVisited,visitedTyped] using present
      have oldAbsent : nativeIntSetContains before.heap (.reference visited) (layout.label child) = some false := by
        simpa only [nativeIntSetContains,poppedVisited,visitedTyped] using absent
      obtain ⟨row,rowMember,debt⟩ := frontier parent oldPresent child member oldAbsent
      exact ⟨row,by simpa only [decomposition] using rowMember,(debtFrame row _).mpr debt⟩
    obtain ⟨active,label,shape⟩ := poppedRow
    dsimp only at label shape
    rw [label] at prepare scan poppedFrontier
    have prepareHistory := sourceRebuildPrepare_history poppedStorage prepare
    have preparedStorage := maintainedHistory_projection poppedStorage prepareHistory
    have preparedReads := sourceRebuildPrepare_semanticGraphReads poppedStorage poppedReads visitedOwned prepare
    have preparedVisitedOwned := maintainedHistory_existingOwner poppedStorage visitedOwned prepareHistory
    obtain ⟨current,currentVisited,membership,clock⟩ := sourceRebuildPrepare_visitedMembership poppedVisited prepare
    obtain ⟨preparedRootOwned,preparedRoots⟩ := sourceRebuildPrepare_rootListFrame poppedStorage rootOwned poppedRoots prepare
    have preparedPending := sourceRebuildPendingStack_prepare poppedPending prepare
    have preparedSemantic := sourceRebuildSemanticPendingRows_prepare poppedSemantic prepare
    have preparedActive : ∃ address index, nextPre = .reference address ∧
        prepared.owners address = some (.privateStorage 11) ∧
        prepared.heap address = some (.array [sourceRebuildSemanticReceiver layout allsources active,.integer index]) ∧
        SourceRebuildSemanticActiveFrontier prepared layout successors rootValues allsources visited priorRows active index := by
      rcases shape with none | ⟨address,index,equal,owned,typed⟩
      · rw [none] at prepare poppedFrontier
        cases active with
        | none =>
          obtain ⟨address,equal,owned,typed,activeFrontier⟩ := sourceRebuildPrepare_rootFreshActiveFrontier
            virtualLabel poppedRoots poppedPending poppedFrontier poppedVisited prepare
          exact ⟨address,0,equal,owned,typed,activeFrontier⟩
        | some entered =>
          obtain ⟨address,equal,owned,typed,activeFrontier⟩ := sourceRebuildPrepare_freshActiveFrontier
            poppedStorage poppedReads virtualLabel poppedPending poppedFrontier visitedOwned poppedVisited prepare
          exact ⟨address,0,equal,owned,typed,activeFrontier⟩
      · rw [equal] at prepare poppedFrontier
        obtain ⟨preparedEqual,timeEqual,activeFrontier⟩ := sourceRebuildPrepare_resumeActiveFrontier (before := ⟨popped,before.owners⟩) (active := active) owned typed poppedFrontier prepare
        have preparedOwner := (sourceRebuildPrepare_existingCursorFrame (before := ⟨popped,before.owners⟩) owned typed prepare).1
        have preparedTyped := (sourceRebuildPrepare_existingCursorFrame (before := ⟨popped,before.owners⟩) owned typed prepare).2
        exact ⟨address,index,preparedEqual,preparedOwner,preparedTyped,activeFrontier⟩
    obtain ⟨address,index,equal,cursorOwned,cursorTyped,activeFrontier⟩ := preparedActive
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
    have scanResult : ∃ finalRows, SourceRebuildPendingStack iterated stack finalRows ∧
        SourceRebuildSemanticPendingRows iterated layout allsources finalRows ∧
        SourceRebuildSemanticFrontier iterated layout successors rootValues allsources visited finalRows := by
      cases active with
      | none =>
        obtain ⟨frontierRows,frontierPending,afterFrontier⟩ := sourceRebuildRootScan_semanticFrontier
          preparedStorage preparedReads preparedRootOwned preparedRoots real preparedPending cursorOwned cursorTyped
          currentVisited preparedField activeFrontier scan
        obtain ⟨shapeRows,shapePending,afterSemantic⟩ := sourceRebuildRootScan_semanticPendingRows
          preparedStorage preparedReads preparedRootOwned preparedRoots real preparedPending preparedSemantic cursorOwned cursorTyped
          preparedField scan
        have same := sourceRebuildPendingStack_rowsUnique frontierPending shapePending
        exact ⟨frontierRows,frontierPending,by simpa only [same] using afterSemantic,afterFrontier⟩
      | some entered =>
        obtain ⟨frontierRows,frontierPending,afterFrontier⟩ := sourceRebuildScan_semanticFrontier
          preparedStorage preparedReads preparedRootOwned preparedRoots preparedPending cursorOwned cursorTyped
          currentVisited preparedField activeFrontier scan
        obtain ⟨shapeRows,shapePending,afterSemantic⟩ := sourceRebuildScan_semanticPendingRows
          preparedStorage preparedReads preparedRootOwned preparedRoots preparedPending preparedSemantic cursorOwned cursorTyped
          preparedField scan
        have same := sourceRebuildPendingStack_rowsUnique frontierPending shapePending
        exact ⟨frontierRows,frontierPending,by simpa only [same] using afterSemantic,afterFrontier⟩
    obtain ⟨iteratedRows,iteratedPending,iteratedSemantic,iteratedFrontier⟩ := scanResult
    have scanHistory := sourceRebuildScan_history preparedStorage scan
    have iteratedStorage := maintainedHistory_projection preparedStorage scanHistory
    have iteratedReads := sourceRebuildScan_semanticGraphReads preparedStorage preparedReads scan
    have iteratedVisitedOwned := maintainedHistory_existingOwner preparedStorage preparedVisitedOwned scanHistory
    have iteratedVisited := (sourceRebuildScan_visitedFrame scan visited current currentVisited).trans currentVisited
    obtain ⟨iteratedRootOwned,iteratedRoots⟩ := sourceRebuildScan_rootListFrame preparedStorage preparedRootOwned preparedRoots
      preparedPending.owned cursorOwned cursorTyped preparedField scan
    have third := maintainedHistory_attributeFrame (second.trans (first.trans attributeTyped)) scanHistory
    exact ih iteratedStorage iteratedReads iteratedRootOwned iteratedRoots iteratedVisitedOwned iteratedVisited
      iteratedPending iteratedSemantic iteratedFrontier (by simpa only [readAttribute,third,second,first] using field)

end LNF.Reducible.DfsD3
