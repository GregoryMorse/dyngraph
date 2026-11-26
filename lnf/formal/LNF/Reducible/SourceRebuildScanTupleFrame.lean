module

public import LNF.Reducible.SourceRebuildTupleProtection
import LNF.Reducible.SourceRebuildSemanticNext

public section

/-! Existing pending tuple protection through actual preparation and scan. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem allocation_oldOwner {before after : OwnedHeap}
    {address location : Nat} {role oldRole : StorageRole} {object oldObject : Object}
    (typed : before.heap location = some oldObject)
    (owned : before.owners location = some oldRole)
    (run : allocateOwned before address role object = some after) :
    after.owners location = some oldRole := by
  have different : location ≠ address := by
    intro same
    have fresh := allocateOwned_fresh run
    rw [← same,typed] at fresh
    cases fresh
  obtain ⟨heap,owners⟩ := allocateOwned_result run
  simpa [owners,different] using owned

theorem sourceRebuildEnterClock_existingTupleFrame {before after : OwnedHeap}
    {intervals reverse visited stack : Nat} {node time : Int} {values : List Value}
    (owned : before.owners stack = some (.privateStorage 12))
    (typed : before.heap stack = some (.array values))
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    after.owners stack = some (.privateStorage 12) ∧ after.heap stack = some (.array values) := by
  have finalTyped := sourceRebuildEnterClock_arrayContents typed run
  cases run with
  | @enter visitedHeap afterHeap intervalled cell visit interval reverseWrite =>
    obtain ⟨previous,current,visitedTyped,currentTyped,membership⟩ := rebuildVisitedInsert_membership visit
    have different : stack ≠ visited := by
      intro same
      rw [same,visitedTyped] at typed
      cases typed
    have visitedStack := (visitedInsert_otherSetFrame different visit).trans typed
    cases interval with
    | @store allocated assigned allocate assign =>
      have allocatedOwner := allocation_oldOwner (before := ⟨visitedHeap,before.owners⟩)
        (after := allocated) visitedStack owned allocate
      exact ⟨allocatedOwner,finalTyped⟩

theorem sourceRebuildPre_existingTupleFrame {before after : OwnedHeap}
    {graph allsources stack : Nat} {order : Option Nat} {node : Int} {pre : Value} {values : List Value}
    (owned : before.owners stack = some (.privateStorage 12))
    (typed : before.heap stack = some (.array values))
    (run : SourceRebuildPreRun graph allsources order node before pre after) :
    after.owners stack = some (.privateStorage 12) ∧ after.heap stack = some (.array values) := by
  cases run with
  | native mode source allocate =>
    exact ⟨allocation_oldOwner typed owned allocate,
      (allocateOwned_existingObjects allocate _ _ typed).trans typed⟩
  | sorted mode source keys enumeration allocate =>
    exact ⟨allocation_oldOwner typed owned allocate,
      (allocateOwned_existingObjects allocate _ _ typed).trans typed⟩

theorem sourceRebuildPrepare_existingTupleFrame {before after : OwnedHeap}
    {intervals reverse graph allsources visited stack : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre cursor : Value} {values : List Value}
    (owned : before.owners stack = some (.privateStorage 12))
    (typed : before.heap stack = some (.array values))
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before cursor nextTime after) :
    after.owners stack = some (.privateStorage 12) ∧ after.heap stack = some (.array values) := by
  cases run with
  | fresh pending clock iterator =>
    obtain ⟨enteredOwner,enteredTyped⟩ := sourceRebuildEnterClock_existingTupleFrame owned typed clock
    exact sourceRebuildPre_existingTupleFrame enteredOwner enteredTyped iterator
  | resume => exact ⟨owned,typed⟩

theorem sourceRebuildExitClock_existingTupleFrame {before after : OwnedHeap}
    {tree children intervals reverse graph tuple : Nat} {node time : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners tuple = some (.privateStorage 12))
    (typed : before.heap tuple = some (.array values))
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    after.owners tuple = some (.privateStorage 12) ∧ after.heap tuple = some (.array values) := by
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
    have tupleTyped := (first tuple (.privateStorage 12) owned (by simp)).trans typed
    exact ⟨owned,(dictionaryWrite_array_frame tupleTyped reverseWrite).trans tupleTyped⟩

theorem sourceRebuildScan_existingTupleFrame {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited cursor tuple : Nat}
    {node time finalTime cursorIndex : Int} {localIndex : Nat}
    {receiver : Value} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer cursorIndex]))
    (owned : before.owners tuple = some (.privateStorage 12))
    (typed : before.heap tuple = some (.array values))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none node time
      (.reference cursor) localIndex before finalTime after) :
    after.owners tuple = some (.privateStorage 12) ∧ after.heap tuple = some (.array values) := by
  induction run generalizing cursorIndex with
  | skip next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentTuple := sourceRebuildNativeNext_existingTupleFrame cursorOwned owned cursorTyped typed next
    have currentCursor := sourceRebuildNativeNext_cursorContents cursorTyped next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    exact ih current stackOwned cursorOwned currentCursor owned currentTuple
      (by simpa only [readAttribute,frame] using childField)
  | child next guard descend =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentTuple := sourceRebuildNativeNext_existingTupleFrame cursorOwned owned cursorTyped typed next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    exact sourceRebuildDescend_existingTupleFrame current stackOwned owned currentTuple
      (by simpa only [readAttribute,frame] using childField) descend
  | exhausted next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentTuple := sourceRebuildNativeNext_existingTupleFrame cursorOwned owned cursorTyped typed next
    exact sourceRebuildExitClock_existingTupleFrame current owned currentTuple clock

end LNF.Reducible.DfsD3
