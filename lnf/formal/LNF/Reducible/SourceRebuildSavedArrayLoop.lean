module

import LNF.Reducible.SourceRebuildSavedArrayPreparation
public import LNF.Reducible.SourceWholeRebuildPendingStack
import LNF.Reducible.SourceRebuildSemanticNext

public section

/-! Saved arrays through the actual native finite DFS loop. Pending stack and
cursor provenance are derived along execution, never assumed at AFTER. -/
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

private theorem nativeNextFrame {before : OwnedHeap} {after : Heap}
    {cursor localIndex address token : Nat} {receiver : Value} {index : Int}
    {result : Option Int} {values : List Value}
    (owned : before.owners address = some (.privateStorage token))
    (typed : before.heap address = some (.array values))
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer index]))
    (notCursor : token ≠ 11)
    (run : SourceRebuildNextRun none (.reference cursor) localIndex before.heap result after) :
    after address = some (.array values) := by
  have separate := storage_roles_separate before.owners address cursor
    (.privateStorage token) (.privateStorage 11) owned cursorOwned (by simpa using notCursor)
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    rw [arraySet_result cursorTyped advance]
    exact (replaceObject_other _ _ _ _ separate).trans typed
  | nativeDone => exact typed
  | sortedYield mode => cases mode
  | sortedDone mode => cases mode

private theorem scanFrame {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited cursor localIndex address token : Nat}
    {node time finalTime cursorIndex : Int} {receiver : Value} {rows : List RebuildPendingRow}
    {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer cursorIndex]))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (typed : before.heap address = some (.array values))
    (owned : before.owners address = some (.privateStorage token))
    (notStack : token ≠ 2) (notCursor : token ≠ 11)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none node time
      (.reference cursor) localIndex before finalTime after) :
    after.heap address = some (.array values) := by
  induction run generalizing cursorIndex rows with
  | skip next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have currentCursor := sourceRebuildNativeNext_cursorContents cursorTyped next
    have saved := nativeNextFrame owned typed cursorOwned cursorTyped notCursor next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    exact ih current currentPending cursorOwned currentCursor
      (by simpa only [readAttribute,frame] using childField) saved owned
  | child next guard descend =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have saved := nativeNextFrame owned typed cursorOwned cursorTyped notCursor next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    exact (sourceRebuildDescend_savedArray current currentPending.owned owned notStack saved
      (by simpa only [readAttribute,frame] using childField) descend).2
  | exhausted next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have saved := nativeNextFrame owned typed cursorOwned cursorTyped notCursor next
    exact (exitPrivateArrayFrame current owned saved clock).2

private theorem popFrame {before : OwnedHeap} {after : Heap}
    {stack address token : Nat} {rows values : List Value} {value : Value}
    (stackTyped : before.heap stack = some (.array rows))
    (stackOwned : before.owners stack = some (.privateStorage 2))
    (typed : before.heap address = some (.array values))
    (owned : before.owners address = some (.privateStorage token))
    (notStack : token ≠ 2)
    (pop : arrayPopLast before.heap (.reference stack) = some (value,after)) :
    after address = some (.array values) := by
  have separate := storage_roles_separate before.owners address stack
    (.privateStorage token) (.privateStorage 2) owned stackOwned (by simpa using notStack)
  simp only [arrayPopLast,stackTyped] at pop
  cases reversed : rows.reverse <;> simp only [reversed] at pop
  · cases pop
  · obtain ⟨rfl,rfl⟩ := Option.some.inj pop
    exact (replaceObject_other _ _ _ _ separate).trans typed

theorem sourceRebuildWhile_savedArrayFrame {before after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited address token : Nat}
    {time finalTime : Int} {rows : List RebuildPendingRow} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (typed : before.heap address = some (.array values))
    (owned : before.owners address = some (.privateStorage token))
    (notStack : token ≠ 2) (notCursor : token ≠ 11)
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none
      time before finalTime after) :
    after.heap address = before.heap address ∧ after.owners address = some (.privateStorage token) := by
  constructor
  · have result : after.heap address = some (.array values) := by
      induction run generalizing rows with
      | done => exact typed
      | step length notEmpty pop nodeRead preRead prepare scan tail ih =>
        obtain ⟨priorRows,tuple,decomposition,valueEqual,poppedPending,poppedCursor⟩ :=
          sourceRebuildPendingStack_pop pending pop nodeRead preRead
        have poppedTyped := popFrame pending.contents pending.owned typed owned notStack pop
        have poppedHistory : MaintainedBackendHistory tree children intervals reverse graph _ _ :=
          .array (rebuildArrayPop_mutation pop) (.done _)
        have poppedStorage := maintainedHistory_projection storage poppedHistory
        have prepareHistory := sourceRebuildPrepare_history poppedStorage prepare
        have preparedStorage := maintainedHistory_projection poppedStorage prepareHistory
        have preparedPending := sourceRebuildPendingStack_prepare poppedPending prepare
        obtain ⟨address',receiver,index,equal,cursorOwned,cursorTyped⟩ :=
          sourceRebuildPendingCursor_prepare poppedCursor prepare
        subst_vars
        obtain ⟨preparedOwner,preparedTyped⟩ := sourceRebuildPrepare_savedArray (owned := by exact owned) (typed := by exact poppedTyped) prepare
        obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
        have first := maintainedHistory_attributeFrame attributeTyped poppedHistory
        dsimp only at first
        have second := maintainedHistory_attributeFrame (first.trans attributeTyped) prepareHistory
        dsimp only at second
        have iteratedTyped := scanFrame preparedStorage preparedPending cursorOwned cursorTyped
          (by simpa only [readAttribute,second,first] using childField) preparedTyped preparedOwner notStack notCursor scan
        obtain ⟨iteratedRows,iteratedPending⟩ := sourceRebuildPendingStack_scan preparedStorage preparedPending
          cursorOwned cursorTyped (by simpa only [readAttribute,second,first] using childField) scan
        have scanHistory := sourceRebuildScan_history preparedStorage scan
        have iteratedStorage := maintainedHistory_projection preparedStorage scanHistory
        have third := maintainedHistory_attributeFrame (second.trans (first.trans attributeTyped)) scanHistory
        have iteratedOwner := maintainedHistory_oldOwners preparedStorage scanHistory _ _ preparedOwner
        exact ih iteratedStorage iteratedPending
          (by simpa only [readAttribute,third,second,first] using childField) iteratedTyped iteratedOwner
    exact result.trans typed.symm
  · exact maintainedHistory_oldOwners storage (sourceRebuildWhile_history storage run) _ _ owned

end LNF.Reducible.DfsD3
