module

public import LNF.Reducible.SourceRebuildPendingPreparation
import LNF.Reducible.SourceRebuildSemanticNext

public section

/-! Induction on actual finite native scan/while protects pending rows.
    Final stack emptiness follows from the executed done guard, not coverage. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem exitPrivateArrayFrame {before after : OwnedHeap}
    {tree children intervals reverse graph tuple token : Nat} {node time : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners tuple = some (.privateStorage token))
    (typed : before.heap tuple = some (.array values))
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    after.owners tuple = some (.privateStorage token) ∧ after.heap tuple = some (.array values) := by
  cases run with
  | exit lookup slot reverseWrite =>
    obtain ⟨clock⟩ := storage.core.clock
    obtain ⟨address,reference,cellOwned⟩ := clock.cellsOwned node _ lookup
    rw [reference] at slot
    have actual := slot
    cases cellTyped : before.heap address <;> simp [arraySet,cellTyped] at slot
    rename_i object
    cases object <;> try simp at slot
    have first := arraySet_roleFrame cellTyped cellOwned actual
    have tupleTyped := (first tuple (.privateStorage token) owned (by simp)).trans typed
    exact ⟨owned,(dictionaryWrite_array_frame tupleTyped reverseWrite).trans tupleTyped⟩

theorem sourceRebuildPendingStack_nativeNext {before : OwnedHeap} {after : Heap}
    {stack cursor localIndex : Nat} {receiver : Value} {index : Int} {result : Option Int}
    {rows : List RebuildPendingRow}
    (pending : SourceRebuildPendingStack before stack rows)
    (owned : before.owners cursor = some (.privateStorage 11))
    (typed : before.heap cursor = some (.array [receiver,.integer index]))
    (run : SourceRebuildNextRun none (.reference cursor) localIndex before.heap result after) :
    SourceRebuildPendingStack ⟨after,before.owners⟩ stack rows := by
  have arrayFrame : ∀ address values, address ≠ cursor → before.heap address = some (.array values) →
      after address = some (.array values) := by
    intro address values separate addressTyped
    cases run with
    | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
      rw [arraySet_result typed advance]
      exact (replaceObject_other _ _ _ _ separate).trans addressTyped
    | nativeDone => exact addressTyped
    | sortedYield mode => cases mode
    | sortedDone mode => cases mode
  have stackSeparate := storage_roles_separate before.owners stack cursor privateStackRole
    (.privateStorage 11) pending.owned owned (by decide)
  refine ⟨pending.owned,arrayFrame _ _ stackSeparate pending.contents,?_,?_⟩
  · intro row member
    obtain ⟨rowOwner,rowTyped⟩ := pending.tuples row member
    have separate := storage_roles_separate before.owners row.1 cursor (.privateStorage 12)
      (.privateStorage 11) rowOwner owned (by decide)
    exact ⟨rowOwner,arrayFrame _ _ separate rowTyped⟩
  · intro row member
    rcases pending.cursors row member with none | ⟨address,rowReceiver,rowIndex,equal,rowOwner,rowTyped⟩
    · exact Or.inl none
    · by_cases same : address = cursor
      · subst address
        exact Or.inr ⟨cursor,receiver,(if result = none then index else index + 1),equal,owned,
          sourceRebuildNativeNext_cursorContents typed run⟩
      · exact Or.inr ⟨address,rowReceiver,rowIndex,equal,rowOwner,arrayFrame _ _ same rowTyped⟩

theorem sourceRebuildPendingStack_exitClock {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {node time : Int} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceRebuildPendingStack after stack rows := by
  obtain ⟨stackOwner,stackTyped⟩ := exitPrivateArrayFrame storage pending.owned pending.contents run
  refine ⟨stackOwner,stackTyped,?_,?_⟩
  · intro row member
    obtain ⟨owned,typed⟩ := pending.tuples row member
    exact exitPrivateArrayFrame storage owned typed run
  · intro row member
    rcases pending.cursors row member with none | ⟨address,receiver,index,equal,owned,typed⟩
    · exact Or.inl none
    · obtain ⟨afterOwner,afterTyped⟩ := exitPrivateArrayFrame storage owned typed run
      exact Or.inr ⟨address,receiver,index,equal,afterOwner,afterTyped⟩

theorem sourceRebuildPendingStack_scan {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited cursor localIndex : Nat}
    {node time finalTime cursorIndex : Int} {receiver : Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer cursorIndex]))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none node time
      (.reference cursor) localIndex before finalTime after) :
    ∃ finalRows, SourceRebuildPendingStack after stack finalRows := by
  induction run generalizing cursorIndex rows with
  | skip next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have currentCursor := sourceRebuildNativeNext_cursorContents cursorTyped next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    exact ih current currentPending cursorOwned currentCursor
      (by simpa only [readAttribute,frame] using childField)
  | child next guard descend =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have currentCursor := sourceRebuildNativeNext_cursorContents cursorTyped next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    obtain ⟨parentTuple,childTuple,finalPending⟩ := sourceRebuildPendingStack_descend current currentPending
      (Or.inr ⟨cursor,receiver,_,rfl,cursorOwned,currentCursor⟩)
      (by simpa only [readAttribute,frame] using childField) descend
    exact ⟨_,finalPending⟩
  | exhausted next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    exact ⟨rows,sourceRebuildPendingStack_exitClock current currentPending clock⟩

theorem sourceRebuildWhile_pendingStack_empty {before after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited : Nat}
    {time finalTime : Int} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none
      time before finalTime after) : SourceRebuildPendingStack after stack [] := by
  induction run generalizing rows with
  | done guard =>
    have length : rows.length = 0 := by simpa [sourceArrayLength,pending.contents] using guard
    have empty : rows = [] := by
      cases rows with
      | nil => rfl
      | cons head tail => simp at length
    subst rows
    exact pending
  | step length notEmpty pop nodeRead preRead prepare scan tail ih =>
    obtain ⟨priorRows,tuple,decomposition,valueEqual,poppedPending,poppedCursor⟩ :=
      sourceRebuildPendingStack_pop pending pop nodeRead preRead
    have poppedHistory : MaintainedBackendHistory tree children intervals reverse graph _ _ :=
      .array (rebuildArrayPop_mutation pop) (.done _)
    have poppedStorage := maintainedHistory_projection storage poppedHistory
    have prepareHistory := sourceRebuildPrepare_history poppedStorage prepare
    have preparedStorage := maintainedHistory_projection poppedStorage prepareHistory
    have preparedPending := sourceRebuildPendingStack_prepare poppedPending prepare
    obtain ⟨address,receiver,index,equal,cursorOwned,cursorTyped⟩ := sourceRebuildPendingCursor_prepare poppedCursor prepare
    subst_vars
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have first := maintainedHistory_attributeFrame attributeTyped poppedHistory
    dsimp only at first
    have second := maintainedHistory_attributeFrame (first.trans attributeTyped) prepareHistory
    dsimp only at second
    obtain ⟨iteratedRows,iteratedPending⟩ := sourceRebuildPendingStack_scan preparedStorage preparedPending
      cursorOwned cursorTyped (by simpa only [readAttribute,second,first] using childField) scan
    have scanHistory := sourceRebuildScan_history preparedStorage scan
    have iteratedStorage := maintainedHistory_projection preparedStorage scanHistory
    have third := maintainedHistory_attributeFrame (second.trans (first.trans attributeTyped)) scanHistory
    exact ih iteratedStorage iteratedPending
      (by simpa only [readAttribute,third,second,first] using childField)

end LNF.Reducible.DfsD3
