module

public import LNF.Reducible.SourceRebuildConstructedKeys
public import LNF.Reducible.SourceDeletionSetFrames

public section

/-! Actual scans retain the closed native key frontier or produce one unvisited
    pending child. Root membership makes nonvirtuality follow from the guard.
    Cursor ownership is needed only in native mode. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure SourceRebuildRowContents (state : OwnedHeap)
    (tree children parents roots : Nat) (root node : Int)
    (childData : Int → Option (List Value)) (parentData : Int → Option Value)
    (childOrder parentOrder : List Int) (rootValues nodeValues rootsValues : List Value) : Prop where
  treeTyped : ∃ entries order, state.heap tree = some (.attributes entries order)
  rootRead : readAttribute state.heap (.reference tree) "virtual_root" = some (.integer root)
  successorField : readAttribute state.heap (.reference tree) "succ" = some (.reference children)
  parentField : readAttribute state.heap (.reference tree) "pred" = some (.reference parents)
  rootsField : readAttribute state.heap (.reference tree) "root_succ" = some (.reference roots)
  parentTyped : state.heap parents = some (.dictionary parentData parentOrder)
  rootsTyped : state.heap roots = some (.array rootsValues)
  view : SnapshotDictionaryLists state.heap children childData childOrder
  rootData : childData root = some rootValues
  sourceData : childData node = some nodeValues

theorem sourceRebuildRowContents_ownedTreeFrame {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots : Nat} {root node : Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues nodeValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (rows : SourceRebuildRowContents before tree children parents roots root node childData parentData
      childOrder parentOrder rootValues nodeValues rootsValues)
    (frame : OwnedTreeFrame before after) :
    SourceRebuildRowContents after tree children parents roots root node childData parentData
      childOrder parentOrder rootValues nodeValues rootsValues := by
  have treeFrame := (frame _ .treeAttributes storage.core.fields.owned rfl).1
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) rows.parentField
  have rootsOwned := treeFieldRegistry_readOwner (role := .rootChildren) storage.core.fields (by decide) rows.rootsField
  obtain ⟨entries,order,typed⟩ := rows.treeTyped
  exact ⟨⟨entries,order,treeFrame.trans typed⟩,
    (ownedTreeFrame_attribute frame storage.core.fields.owned _).trans rows.rootRead,
    (ownedTreeFrame_attribute frame storage.core.fields.owned _).trans rows.successorField,
    (ownedTreeFrame_attribute frame storage.core.fields.owned _).trans rows.parentField,
    (ownedTreeFrame_attribute frame storage.core.fields.owned _).trans rows.rootsField,
    (frame _ .parentDictionary parentOwned rfl).1.trans rows.parentTyped,
    (frame _ .rootChildren rootsOwned rfl).1.trans rows.rootsTyped,
    nodeClock_childrenData_frame storage.core.children rows.view frame,rows.rootData,rows.sourceData⟩

theorem sourceRebuildNext_treeSetFrames {before : OwnedHeap} {after : Heap}
    {order : Option Nat} {pre : Value} {index : Nat} {result : Option Int}
    (owned : order = none → ∀ address, pre = .reference address →
      before.owners address = some (.privateStorage 11))
    (run : SourceRebuildNextRun order pre index before.heap result after) :
    OwnedTreeFrame before ⟨after,before.owners⟩ ∧ SetObjectFrame before.heap after := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    have actual := advance
    cases pre <;> try simp [arraySet] at advance
    rename_i address
    exact ⟨ownedTreeFrame_ofHeapFrame (arraySet_foreign_frame (owned mode address rfl) rfl actual),
      arrayMutation_setObjectFrame (arraySet_mutation actual)⟩
  | nativeDone => exact ⟨fun _ _ _ _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl⟩
  | sortedYield => exact ⟨fun _ _ _ _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl⟩
  | sortedDone => exact ⟨fun _ _ _ _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl⟩

theorem sourceRebuildExitClock_treeSetFrames {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    OwnedTreeFrame before after ∧ SetObjectFrame before.heap after.heap := by
  cases run with
  | exit lookup slot reverseWrite =>
    obtain ⟨clock⟩ := storage.core.clock
    obtain ⟨address,reference,owned⟩ := clock.cellsOwned _ _ lookup
    rw [reference] at slot
    exact ⟨nodeClock_ownedTreeFrame_trans
      (ownedTreeFrame_ofHeapFrame (arraySet_foreign_frame owned rfl slot))
      (nodeClock_reverseWrite_treeFrame (maintainedStorage_array storage (arraySet_mutation slot)) reverseWrite),
      setObjectFrame_trans (arrayMutation_setObjectFrame (arraySet_mutation slot))
        (dictionaryMutation_setFrame (dictionaryWrite_dictionaryMutation reverseWrite))⟩

theorem sourceRebuildScan_constructedKeys {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots stack token visited : Nat}
    {root node time finalTime : Int} {order : Option Nat} {pre : Value} {index : Nat}
    {previous : List Value} {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues nodeValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (rows : SourceRebuildRowContents before tree children parents roots root node childData parentData
      childOrder parentOrder rootValues nodeValues rootsValues)
    (sameKeys : SnapshotSameChildParentKeys childData parentData)
    (stackOwned : before.owners stack = some (.privateStorage token))
    (cursorOwned : order = none → ∀ address, pre = .reference address →
      before.owners address = some (.privateStorage 11))
    (visitedTyped : before.heap visited = some (.set previous))
    (rootVisited : .integer root ∈ previous)
    (keys : SourceRebuildConstructedKeys childData root previous none)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited order node time pre index before finalTime after) :
    (SnapshotDictionaryLists after.heap children childData childOrder ∧
      after.heap parents = some (.dictionary parentData parentOrder) ∧
      after.heap visited = some (.set previous) ∧ finalTime = time + 1) ∨
    (∃ child : Int, ∃ childAfter : Int → Option (List Value), ∃ parentAfter : Int → Option Value,
      .integer child ∉ previous ∧
      SnapshotDictionaryLists after.heap children childAfter (childOrder ++ [child]) ∧
      after.heap parents = some (.dictionary parentAfter (parentOrder ++ [child])) ∧
      after.heap visited = some (.set previous) ∧
      SnapshotSameChildParentKeys childAfter parentAfter ∧
      SourceRebuildConstructedKeys childAfter root previous (some child) ∧ finalTime = time) := by
  induction run with
  | skip next guard tail ih =>
    obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames cursorOwned next
    have nextStorage := maintainedHistory_projection storage (sourceRebuildNext_history next)
    exact ih nextStorage (sourceRebuildRowContents_ownedTreeFrame storage rows treeFrame)
      stackOwned cursorOwned ((setFrame _ _ visitedTyped).trans visitedTyped)
  | @child localIndex before after nextHeap child next guard descend =>
    obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames cursorOwned next
    have nextStorage := maintainedHistory_projection storage (sourceRebuildNext_history next)
    have nextRows := sourceRebuildRowContents_ownedTreeFrame storage rows treeFrame
    have nextVisited := (setFrame _ _ visitedTyped).trans visitedTyped
    have absent : .integer child ∉ previous := by
      simpa only [nativeIntSetContains,nextVisited,Option.some.injEq,decide_eq_false_iff_not] using guard
    have different : child ≠ root := by intro same; apply absent; simpa [same] using rootVisited
    obtain ⟨childAfter,parentAfter,view,parentTyped,afterVisited,afterSame,frontier⟩ :=
      sourceRebuildDescend_constructedKeys nextStorage nextRows.treeTyped nextRows.rootRead nextRows.successorField
        nextRows.parentField nextRows.rootsField nextRows.parentTyped nextRows.rootsTyped nextRows.view
        nextRows.rootData nextRows.sourceData sameKeys stackOwned nextVisited keys different guard descend
    exact Or.inr ⟨child,childAfter,parentAfter,absent,view,parentTyped,afterVisited,afterSame,frontier,rfl⟩
  | exhausted next clock =>
    obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames cursorOwned next
    have nextStorage := maintainedHistory_projection storage (sourceRebuildNext_history next)
    have nextRows := sourceRebuildRowContents_ownedTreeFrame storage rows treeFrame
    obtain ⟨clockFrame,clockSetFrame⟩ := sourceRebuildExitClock_treeSetFrames nextStorage clock
    have finalRows := sourceRebuildRowContents_ownedTreeFrame nextStorage nextRows clockFrame
    exact Or.inl ⟨finalRows.view,finalRows.parentTyped,
      (clockSetFrame _ _ ((setFrame _ _ visitedTyped).trans visitedTyped)).trans
        ((setFrame _ _ visitedTyped).trans visitedTyped),rfl⟩

end LNF.Reducible.DfsD3
