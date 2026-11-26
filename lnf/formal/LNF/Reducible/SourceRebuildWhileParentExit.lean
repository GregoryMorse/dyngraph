module

public import LNF.Reducible.SourceRebuildParentOpenAtExit
import LNF.Reducible.SourceRebuildWhilePendingDistinct
import LNF.Reducible.SourceRebuildPendingEntryOrder
import LNF.Reducible.SourceRebuildPopPendingDistinct
import LNF.Reducible.SourceRebuildScanPendingDistinct

public section

/-! A derived certificate for the exact executed finite native while trace.
    It derives that every child exit leaves its concrete integer parent open.
    Suspended chains, open payloads and clock bounds come from actual transitions. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceRebuildWhileParentExitHistory
    (tree children intervals reverse graph parents allsources stack visited : Nat) :
    {time : Int} → {before : OwnedHeap} → {finalTime : Int} → {after : OwnedHeap} →
    SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none
      time before finalTime after → Prop where
  | done {time : Int} {state : OwnedHeap} {rows : List RebuildPendingRow}
      {guard : sourceArrayLength state.heap (.reference stack) = some (.integer 0)}
      (pending : SourceRebuildPendingStack state stack rows)
      (unique : SourceRebuildPendingDistinct rows)
      (ordered : SourceRebuildPendingParentChain state.heap parents rows) :
      SourceRebuildWhileParentExitHistory tree children intervals reverse graph parents allsources stack visited
        (.done (time := time) guard)
  | step {before prepared iterated after : OwnedHeap} {popped : Heap} {tuple pre nextPre : Value}
      {size node time preparedTime nextTime finalTime : Int}
      {length : sourceArrayLength before.heap (.reference stack) = some (.integer size)} {notEmpty : size ≠ 0}
      {pop : arrayPopLast before.heap (.reference stack) = some (tuple,popped)}
      {nodeRead : readSubscript popped tuple (.integer 0) = some (.integer node)}
      {preRead : readSubscript popped tuple (.integer 1) = some pre}
      {prepare : SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
        ⟨popped,before.owners⟩ nextPre preparedTime prepared}
      {scan : SourceRebuildScanRun tree children intervals reverse graph stack visited none node preparedTime nextPre
        0 prepared nextTime iterated}
      {tail : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none
        nextTime iterated finalTime after}
      {beforeRows preparedRows iteratedRows : List RebuildPendingRow}
      (pending : SourceRebuildPendingStack before stack beforeRows)
      (unique : SourceRebuildPendingDistinct beforeRows)
      (ordered : SourceRebuildPendingParentChain before.heap parents beforeRows)
      (preparedPending : SourceRebuildPendingStack prepared stack preparedRows)
      (preparedUnique : SourceRebuildPendingDistinct preparedRows)
      (preparedOrder : SourceRebuildPendingParentChain prepared.heap parents preparedRows)
      (activeParent : readSubscript prepared.heap (.reference parents) (.integer node) =
        some (sourceRebuildPendingParentFrom .none preparedRows))
      (activeAbsent : node ∉ preparedRows.map (fun row => row.2.1))
      (iteratedPending : SourceRebuildPendingStack iterated stack iteratedRows)
      (iteratedUnique : SourceRebuildPendingDistinct iteratedRows)
      (iteratedOrder : SourceRebuildPendingParentChain iterated.heap parents iteratedRows)
      (exitParent : nextTime ≠ preparedTime → ∀ parent,
        readSubscript iterated.heap (.reference parents) (.integer node) = some (.integer parent) →
        SourceRebuildUnfinishedPost iterated.heap intervals parent ∧
        SourceIntervalPostAt iterated.heap intervals node preparedTime ∧ parent ≠ node)
      (tailHistory : SourceRebuildWhileParentExitHistory tree children intervals reverse graph parents allsources stack visited tail) :
      SourceRebuildWhileParentExitHistory tree children intervals reverse graph parents allsources stack visited
        (.step length notEmpty pop nodeRead preRead prepare scan tail)

theorem sourceRebuildWhile_parentExitHistory {before after : OwnedHeap}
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
    (unique : SourceRebuildPendingDistinct pendingRows)
    (ordered : SourceRebuildPendingParentChain before.heap parents pendingRows)
    (openRows : SourceRebuildPendingOpenRows before.heap intervals pendingRows)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode)
    (visitedOwned : before.owners visited = some (.privateStorage 3))
    (visitedTyped : before.heap visited = some (.set previous))
    (keys : SourceRebuildConstructedKeys childData root previous pendingNode)
    (rootReady : .integer root ∈ previous ∨ pendingNode = some root)
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none
      time before finalTime after) :
    SourceRebuildWhileParentExitHistory tree children intervals reverse graph parents allsources stack visited run := by
  induction run generalizing previous pendingRows pendingNode childData parentData childOrder parentOrder with
  | done guard => exact .done (guard := guard) pending unique ordered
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
    obtain ⟨chainPrior,chainTuple,chainSplit,chainValue,chainPending,afterChain,afterParent⟩ :=
      sourceRebuildPendingParentChain_popPrepare storage header.parentField parentTyped visitedOwned
        pending ordered pop nodeRead preRead prepare
    obtain ⟨distinctPrior,distinctTuple,distinctSplit,distinctValue,distinctPending,preparedUnique,preparedAbsent⟩ :=
      sourceRebuildPendingStack_popPrepareDistinct pending unique pop nodeRead preRead prepare
    have distinctRows := sourceRebuildPendingStack_rows_eq preparedPending distinctPending
    have preparedUnique' : SourceRebuildPendingDistinct preparedRows := by
      simpa only [distinctRows] using preparedUnique
    have preparedAbsent' : node ∉ preparedRows.map (fun row => row.2.1) := by
      simpa only [distinctRows] using preparedAbsent
    have sameRows := sourceRebuildPendingStack_rows_eq preparedPending chainPending
    have preparedOrder : SourceRebuildPendingParentChain prepared.heap parents preparedRows := by
      simpa only [sameRows] using afterChain
    have preparedActive : readSubscript prepared.heap (.reference parents) (.integer node) =
        some (sourceRebuildPendingParentFrom .none preparedRows) := by
      simpa only [sameRows] using afterParent
    obtain ⟨openPrior,openTuple,openSplit,openValue,openPending,openUnique,openAbsent,afterOpen,afterActive⟩ :=
      sourceRebuildPendingStack_popPrepareOpenRows storage pending unique openRows pop nodeRead preRead prepare
    have sameOpenRows := sourceRebuildPendingStack_rows_eq preparedPending openPending
    have preparedOpen : SourceRebuildPendingOpenRows prepared.heap intervals preparedRows := by
      simpa only [sameOpenRows] using afterOpen
    have poppedHistory : MaintainedBackendHistory tree children intervals reverse graph before ⟨popped,before.owners⟩ :=
      .array (rebuildArrayPop_mutation pop) (.done _)
    have poppedStorage := maintainedHistory_projection storage poppedHistory
    have prepareHistory := sourceRebuildPrepare_history poppedStorage prepare
    have preparedStorage := maintainedHistory_projection poppedStorage prepareHistory
    have poppedShape := sourceRebuildPop_pendingEntryBounds storage pending.owned shape pop
    have preparedShape := sourceRebuildPrepare_intervalPayloadBelow poppedStorage poppedShape prepare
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
    have originalScan := scan
    rw [cursorEq] at scan
    obtain ⟨iteratedRows,iteratedPendingNode,childAfter,parentAfter,childOrderAfter,parentOrderAfter,
        iteratedPending,iteratedKeyRows,iteratedView,iteratedParent,iteratedVisited,iteratedSame,iteratedKeys,iteratedUnique⟩ :=
      sourceRebuildScan_pendingDistinctConstructedKeys preparedStorage scanRows sameKeys preparedPending preparedUnique' preparedAbsent' preparedKeyRows
        cursorOwned cursorTyped currentTyped rootVisited nodeVisited currentKeys scan
    obtain ⟨orderedFinalRows,orderedFinalPending,orderedFinal⟩ := sourceRebuildScan_pendingParentChain preparedStorage
      scanRows sameKeys preparedPending preparedOrder preparedActive preparedKeyRows cursorOwned cursorTyped
      currentTyped rootVisited nodeVisited currentKeys scan
    have sameFinal := sourceRebuildPendingStack_rows_eq iteratedPending orderedFinalPending
    have iteratedOrder : SourceRebuildPendingParentChain iterated.heap parents iteratedRows := by
      simpa only [sameFinal] using orderedFinal
    have exitParent := sourceRebuildScan_parentOpenOnExit preparedStorage scanRows.parentField preparedActive
      preparedKeyRows preparedOpen preparedAbsent' cursorOwned cursorTyped preparedShape scan
    obtain ⟨openFinalRows,openFinalPending,openFinal⟩ := sourceRebuildScan_pendingOpenRows preparedStorage
      preparedPending cursorOwned cursorTyped scanRows.successorField preparedOpen afterActive preparedAbsent' scan
    have sameFinalOpen := sourceRebuildPendingStack_rows_eq iteratedPending openFinalPending
    have iteratedOpen : SourceRebuildPendingOpenRows iterated.heap intervals iteratedRows := by
      simpa only [sameFinalOpen] using openFinal
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → prepared.owners address = some (.privateStorage 11) := by
      intro _ address equal
      simpa only [← Value.reference.inj equal] using cursorOwned
    have iteratedShape := sourceRebuildScan_intervalPayloadBelow preparedStorage preparedPending.owned
      scanRows.successorField owned preparedShape scan
    have scanHistory := sourceRebuildScan_history preparedStorage scan
    have preparedVisitedOwned : prepared.owners visited = some (.privateStorage 3) :=
      maintainedHistory_existingOwner poppedStorage visitedOwned prepareHistory
    have tailHistory := ih (maintainedHistory_projection preparedStorage scanHistory)
      (sourceRebuildNativeHeader_history preparedHeader scanHistory) iteratedView iteratedParent iteratedSame
      iteratedPending iteratedUnique iteratedOrder iteratedOpen iteratedShape iteratedKeyRows (maintainedHistory_existingOwner preparedStorage preparedVisitedOwned scanHistory)
      iteratedVisited iteratedKeys (Or.inl rootVisited)

    exact .step (length := length) (notEmpty := notEmpty) (pop := pop)
      (nodeRead := nodeRead) (preRead := preRead) (prepare := prepare) (scan := originalScan) (tail := tail)
      pending unique ordered preparedPending preparedUnique' preparedOrder preparedActive preparedAbsent'
      iteratedPending iteratedUnique iteratedOrder exitParent tailHistory

end LNF.Reducible.DfsD3
