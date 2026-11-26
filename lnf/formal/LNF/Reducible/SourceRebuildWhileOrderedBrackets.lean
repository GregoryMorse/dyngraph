module

public import LNF.Reducible.SourceRebuildScanOrderedBrackets
import LNF.Reducible.SourceRebuildWhileEntryOrderRows
import LNF.Reducible.SourceRebuildCompletedPosts
import LNF.Reducible.SourceRebuildScanPendingDistinct

public section
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildWhile_orderedBrackets {before after : OwnedHeap}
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
    (ordered : SourceRebuildPendingEntryOrder before.heap intervals pendingRows)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (openRows : SourceRebuildPendingOpenRows before.heap intervals pendingRows)
    (coverage : SourceRebuildPendingPostCoverage before.heap intervals pendingRows)
    (brackets : SourceRebuildOrderedBrackets before.heap intervals)
    (keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode)
    (visitedOwned : before.owners visited = some (.privateStorage 3))
    (visitedTyped : before.heap visited = some (.set previous))
    (keys : SourceRebuildConstructedKeys childData root previous pendingNode)
    (rootReady : .integer root ∈ previous ∨ pendingNode = some root)
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none
      time before finalTime after) :
    SourceRebuildOrderedBrackets after.heap intervals := by
  induction run generalizing previous pendingRows pendingNode childData parentData childOrder parentOrder with
  | done guard => exact brackets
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
    obtain ⟨distinctPrior,distinctTuple,distinctSplit,distinctValue,distinctPending,prefixUnique,activeAbsent,afterOrder,afterActive⟩ :=
      sourceRebuildPendingEntryOrder_popPrepare storage shape pending unique ordered pop nodeRead preRead prepare
    have sameRows := sourceRebuildPendingStack_rows_eq preparedPending distinctPending
    have preparedUnique : SourceRebuildPendingDistinct preparedRows := by simpa only [sameRows] using prefixUnique
    have preparedAbsent : node ∉ preparedRows.map (fun row => row.2.1) := by simpa only [sameRows] using activeAbsent
    have preparedOrder : SourceRebuildPendingEntryOrder prepared.heap intervals preparedRows := by
      simpa only [sameRows] using afterOrder
    have preparedActive : SourceRebuildActiveEntryAfter prepared.heap intervals preparedRows node := by
      simpa only [sameRows] using afterActive
    obtain ⟨openPrior,openTuple,openSplit,openValue,openPending,openUnique,openAbsent,openPrefix,activeOpen⟩ :=
      sourceRebuildPendingStack_popPrepareOpenRows storage pending unique openRows pop nodeRead preRead prepare
    have sameOpenRows := sourceRebuildPendingStack_rows_eq preparedPending openPending
    have preparedOpenRows : SourceRebuildPendingOpenRows prepared.heap intervals preparedRows := by
      simpa only [sameOpenRows] using openPrefix
    have poppedHistory : MaintainedBackendHistory tree children intervals reverse graph before ⟨popped,before.owners⟩ :=
      .array (rebuildArrayPop_mutation pop) (.done _)
    have poppedStorage := maintainedHistory_projection storage poppedHistory
    have prepareHistory := sourceRebuildPrepare_history poppedStorage prepare
    have preparedStorage := maintainedHistory_projection poppedStorage prepareHistory
    have poppedShape := sourceRebuildPop_pendingEntryBounds storage pending.owned shape pop
    have preparedShape := sourceRebuildPrepare_intervalPayloadBelow poppedStorage poppedShape prepare
    have poppedBrackets := sourceRebuildPop_orderedBrackets storage pending.owned brackets pop
    have preparedBrackets := sourceRebuildPrepare_orderedBrackets poppedStorage poppedShape poppedBrackets prepare
    have poppedCoverage : ∀ candidate, SourceRebuildUnfinishedPost popped intervals candidate →
        candidate = node ∨ ∃ row ∈ prior, row.2.1 = candidate := by
      intro candidate unfinished
      obtain ⟨row,member,equal⟩ := coverage candidate ((sourceRebuildPop_unfinishedPost_iff storage pending.owned pop).mp unfinished)
      rw [split] at member
      rcases List.mem_append.mp member with old | last
      · exact Or.inr ⟨row,old,equal⟩
      · have rowEq : row = (address,node,pre) := by simpa using last
        subst row
        exact Or.inl equal.symm
    have poppedRawShape : SourceIntervalPayloadShape popped intervals := by
      intro candidate value read
      obtain ⟨cell,start,post,reference,array,_,_⟩ := poppedShape candidate value read
      exact ⟨cell,start,post,reference,array⟩
    have afterCoverage := sourceRebuildPrepare_pendingPostConservation poppedStorage poppedRawShape poppedCoverage prepare
    have preparedCoverage : ∀ candidate, SourceRebuildUnfinishedPost prepared.heap intervals candidate →
        candidate = node ∨ ∃ row ∈ preparedRows, row.2.1 = candidate := by
      intro candidate unfinished
      have result := afterCoverage candidate unfinished
      have priorSame := sourceRebuildPendingStack_rows_eq preparedPending
        (sourceRebuildPendingStack_prepare poppedPending prepare)
      simpa only [priorSame] using result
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
      sourceRebuildScan_pendingDistinctConstructedKeys preparedStorage scanRows sameKeys preparedPending preparedUnique preparedAbsent preparedKeyRows
        cursorOwned cursorTyped currentTyped rootVisited nodeVisited currentKeys scan
    obtain ⟨orderedFinalRows,orderedFinalPending,orderedFinal⟩ := sourceRebuildScan_pendingEntryOrder preparedStorage
      preparedPending cursorOwned cursorTyped scanRows.successorField preparedShape preparedOrder preparedActive scan
    have sameFinal := sourceRebuildPendingStack_rows_eq iteratedPending orderedFinalPending
    have iteratedOrder : SourceRebuildPendingEntryOrder iterated.heap intervals iteratedRows := by
      simpa only [sameFinal] using orderedFinal
    have preparedRawShape : SourceIntervalPayloadShape prepared.heap intervals := by
      intro candidate value read
      obtain ⟨cell,start,post,reference,array,_,_⟩ := preparedShape candidate value read
      exact ⟨cell,start,post,reference,array⟩
    have scannedBrackets := sourceRebuildScan_orderedBrackets preparedStorage preparedPending cursorOwned cursorTyped
      scanRows.successorField preparedShape preparedBrackets activeOpen preparedKeyRows preparedCoverage preparedActive scan
    obtain ⟨openFinalRows,openFinalPending,openFinal⟩ := sourceRebuildScan_pendingOpenRows preparedStorage
      preparedPending cursorOwned cursorTyped scanRows.successorField preparedOpenRows activeOpen preparedAbsent scan
    have sameOpenFinal := sourceRebuildPendingStack_rows_eq iteratedPending openFinalPending
    have iteratedOpenRows : SourceRebuildPendingOpenRows iterated.heap intervals iteratedRows := by
      simpa only [sameOpenFinal] using openFinal
    obtain ⟨coverageRows,coveragePending,coverageFinal⟩ := sourceRebuildScan_pendingPostConservation preparedStorage
      preparedPending cursorOwned cursorTyped scanRows.successorField preparedRawShape preparedCoverage scan
    have sameCoverageFinal := sourceRebuildPendingStack_rows_eq iteratedPending coveragePending
    have iteratedCoverage : SourceRebuildPendingPostCoverage iterated.heap intervals iteratedRows := by
      simpa only [sameCoverageFinal] using coverageFinal
    have scanHistory := sourceRebuildScan_history preparedStorage scan
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → prepared.owners address = some (.privateStorage 11) := by
      intro _ address equal
      simpa only [← Value.reference.inj equal] using cursorOwned
    have scannedShape := sourceRebuildScan_intervalPayloadBelow preparedStorage preparedPending.owned
      scanRows.successorField owned preparedShape scan
    have preparedVisitedOwned : prepared.owners visited = some (.privateStorage 3) :=
      maintainedHistory_existingOwner poppedStorage visitedOwned prepareHistory
    have tailHistory := ih (maintainedHistory_projection preparedStorage scanHistory)
      (sourceRebuildNativeHeader_history preparedHeader scanHistory) iteratedView iteratedParent iteratedSame
      iteratedPending iteratedUnique iteratedOrder scannedShape iteratedOpenRows iteratedCoverage scannedBrackets iteratedKeyRows (maintainedHistory_existingOwner preparedStorage preparedVisitedOwned scanHistory)
      iteratedVisited iteratedKeys (Or.inl rootVisited)

    exact tailHistory

end LNF.Reducible.DfsD3
