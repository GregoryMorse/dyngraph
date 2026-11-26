module

public import LNF.Reducible.SourceRebuildNativeArrayShape

public section

/-! Whole finite native while closure from executed pop/prepare/scan. Native
    row existence is derived from the current frontier and popped-row provenance.
    The header contains only BEFORE field reads, not a desired AFTER certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure SourceRebuildNativeHeader (state : OwnedHeap)
    (tree children parents roots : Nat) (root : Int) : Prop where
  treeTyped : ∃ entries order, state.heap tree = some (.attributes entries order)
  rootRead : readAttribute state.heap (.reference tree) "virtual_root" = some (.integer root)
  successorField : readAttribute state.heap (.reference tree) "succ" = some (.reference children)
  parentField : readAttribute state.heap (.reference tree) "pred" = some (.reference parents)
  rootsField : readAttribute state.heap (.reference tree) "root_succ" = some (.reference roots)
  rootsTyped : ∃ values, state.heap roots = some (.array values)

theorem sourceRebuildNativeHeader_history {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots : Nat} {root : Int}
    (header : SourceRebuildNativeHeader before tree children parents roots root)
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) :
    SourceRebuildNativeHeader after tree children parents roots root := by
  obtain ⟨entries,order,typed⟩ := header.treeTyped
  have frame := maintainedHistory_attributeFrame typed run
  obtain ⟨values,arrayTyped⟩ := header.rootsTyped
  exact ⟨⟨entries,order,frame.trans typed⟩,
    by simpa only [readAttribute,frame] using header.rootRead,
    by simpa only [readAttribute,frame] using header.successorField,
    by simpa only [readAttribute,frame] using header.parentField,
    by simpa only [readAttribute,frame] using header.rootsField,
    maintainedHistory_nativeArrayShape arrayTyped run⟩

theorem sourceRebuildWhile_constructedKeys {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots allsources stack visited : Nat}
    {root time finalTime : Int} {previous : List Value} {pendingRows : List RebuildPendingRow}
    {pendingNode : Option Int} {childData : Int → Option (List Value)}
    {parentData : Int → Option Value} {childOrder parentOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (header : SourceRebuildNativeHeader before tree children parents roots root)
    (view : SnapshotDictionaryLists before.heap children childData childOrder)
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (sameKeys : SnapshotSameChildParentKeys childData parentData)
    (pending : SourceRebuildPendingStack before stack pendingRows)
    (keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode)
    (visitedOwned : before.owners visited = some (.privateStorage 3))
    (visitedTyped : before.heap visited = some (.set previous))
    (keys : SourceRebuildConstructedKeys childData root previous pendingNode)
    (rootReady : .integer root ∈ previous ∨ pendingNode = some root)
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none
      time before finalTime after) :
    ∃ childAfter parentAfter childOrderAfter parentOrderAfter current,
      SnapshotDictionaryLists after.heap children childAfter childOrderAfter ∧
      after.heap parents = some (.dictionary parentAfter parentOrderAfter) ∧
      after.heap visited = some (.set current) ∧
      SnapshotSameChildParentKeys childAfter parentAfter ∧
      SourceRebuildConstructedKeys childAfter root current none := by
  induction run generalizing previous pendingRows pendingNode childData parentData childOrder parentOrder with
  | done guard =>
    have length : pendingRows.length = 0 := by simpa [sourceArrayLength,pending.contents] using guard
    have empty : pendingRows = [] := by
      cases pendingRows with
      | nil => rfl
      | cons head tail => simp at length
    have noPending : pendingNode = none := by
      cases pendingNode with
      | none => rfl
      | some child =>
        obtain ⟨prior,tuple,split,initialized,unvisited⟩ := keyRows
        have impossible := congrArg List.length split
        simp [empty] at impossible
    exact ⟨childData,parentData,childOrder,parentOrder,previous,view,parentTyped,visitedTyped,sameKeys,
      by simpa only [noPending] using keys⟩
  | @step before prepared iterated after popped tuple pre nextPre size node time preparedTime nextTime finalTime
      length notEmpty pop nodeRead preRead prepare scan tail ih =>
    obtain ⟨prior,address,split,valueEq,poppedPending,poppedCursor⟩ :=
      sourceRebuildPendingStack_pop pending pop nodeRead preRead
    obtain ⟨pendingEq,initialized,nodeReady⟩ := sourceRebuildPendingKeyRows_pop split keyRows
    have rootPresent : childData root ≠ none := by
      intro absent
      exact ((keys root).mp absent).1 rfl
    have nodePresent : childData node ≠ none := by
      intro absent
      obtain ⟨different,unvisited,notPending⟩ := (keys node).mp absent
      rcases nodeReady with fresh | old
      · exact notPending (by simpa [fresh] using pendingEq)
      · exact unvisited old
    obtain ⟨rootValues,rootData⟩ := Option.ne_none_iff_exists'.mp rootPresent
    obtain ⟨nodeValues,sourceData⟩ := Option.ne_none_iff_exists'.mp nodePresent
    obtain ⟨rootsValues,rootsTyped⟩ := header.rootsTyped
    have rows : SourceRebuildRowContents before tree children parents roots root node childData parentData
        childOrder parentOrder rootValues nodeValues rootsValues :=
      ⟨header.treeTyped,header.rootRead,header.successorField,header.parentField,header.rootsField,
        parentTyped,rootsTyped,view,rootData,sourceData⟩
    obtain ⟨preparedRows,current,preparedPending,preparedKeyRows,currentTyped,nodeVisited,currentView,
        currentParent,currentKeys,subset,cursor,receiver,index,cursorEq,cursorOwned,cursorTyped⟩ :=
      sourceRebuildPendingStack_constructedKeys_pop storage rows pending keyRows visitedOwned visitedTyped keys
        pop nodeRead preRead prepare
    have poppedHistory : MaintainedBackendHistory tree children intervals reverse graph before ⟨popped,before.owners⟩ :=
      .array (rebuildArrayPop_mutation pop) (.done _)
    have poppedStorage := maintainedHistory_projection storage poppedHistory
    have prepareHistory := sourceRebuildPrepare_history poppedStorage prepare
    have preparedStorage := maintainedHistory_projection poppedStorage prepareHistory
    have preparedHeader := sourceRebuildNativeHeader_history
      (sourceRebuildNativeHeader_history header poppedHistory) prepareHistory
    have rootVisited : .integer root ∈ current := by
      rcases rootReady with old | debt
      · exact subset _ old
      · have same : node = root := by
          by_cases fresh : pre = .none
          · have equal : some node = some root := by simpa [fresh] using pendingEq.symm.trans debt
            exact Option.some.inj equal
          · simp [fresh] at pendingEq
            simp [pendingEq] at debt
        simpa [same] using nodeVisited
    obtain ⟨preparedRootValues,preparedRootsTyped⟩ := preparedHeader.rootsTyped
    have scanRows : SourceRebuildRowContents prepared tree children parents roots root node childData parentData
        childOrder parentOrder rootValues nodeValues preparedRootValues :=
      ⟨preparedHeader.treeTyped,preparedHeader.rootRead,preparedHeader.successorField,preparedHeader.parentField,
        preparedHeader.rootsField,currentParent,preparedRootsTyped,currentView,rootData,sourceData⟩
    rw [cursorEq] at scan
    obtain ⟨iteratedRows,iteratedPendingNode,childAfter,parentAfter,childOrderAfter,parentOrderAfter,
        iteratedPending,iteratedKeyRows,iteratedView,iteratedParent,iteratedVisited,iteratedSame,iteratedKeys⟩ :=
      sourceRebuildScan_pendingConstructedKeys preparedStorage scanRows sameKeys preparedPending preparedKeyRows
        cursorOwned cursorTyped currentTyped rootVisited nodeVisited currentKeys scan
    have scanHistory := sourceRebuildScan_history preparedStorage scan
    have preparedVisitedOwned : prepared.owners visited = some (.privateStorage 3) :=
      maintainedHistory_existingOwner poppedStorage visitedOwned prepareHistory
    exact ih (maintainedHistory_projection preparedStorage scanHistory)
      (sourceRebuildNativeHeader_history preparedHeader scanHistory) iteratedView iteratedParent iteratedSame
      iteratedPending iteratedKeyRows (maintainedHistory_existingOwner preparedStorage preparedVisitedOwned scanHistory)
      iteratedVisited iteratedKeys (Or.inl rootVisited)

end LNF.Reducible.DfsD3
