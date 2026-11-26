module

public import LNF.Reducible.SourceRebuildScanIntervalAncestry
import LNF.Reducible.SourceRebuildWhilePendingDistinct
import LNF.Reducible.SourceRebuildCompletedPosts
import LNF.Reducible.SourceRebuildPendingEntryOrder
import LNF.Reducible.SourceRebuildPopPendingDistinct
import LNF.Reducible.SourceRebuildScanPendingDistinct

public section

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildWhile_intervalAncestry {before after : OwnedHeap}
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
    (coverage : SourceRebuildPendingPostCoverage before.heap intervals pendingRows)
    (ancestry : SourceIntervalAncestry before.heap parents intervals)
    (keyRows : SourceRebuildPendingKeyRows pendingRows previous pendingNode)
    (visitedOwned : before.owners visited = some (.privateStorage 3))
    (visitedTyped : before.heap visited = some (.set previous))
    (keys : SourceRebuildConstructedKeys childData root previous pendingNode)
    (rootReady : .integer root ∈ previous ∨ pendingNode = some root)
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none
      time before finalTime after) :
    SourceIntervalAncestry after.heap parents intervals := by
  induction run generalizing previous pendingRows pendingNode childData parentData childOrder parentOrder with
  | done guard => exact ancestry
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
    have poppedParent := arrayMutation_dictionary _ _ (rebuildArrayPop_mutation pop) _ _ _ parentTyped
    have poppedParentField := (sourceRebuildNativeHeader_history header poppedHistory).parentField
    have fullChain : SourceRebuildPendingParentChainFrom before.heap parents .none (prior ++ [(address,node,pre)]) := by
      simpa only [SourceRebuildPendingParentChain,split] using ordered
    obtain ⟨priorChain,activeParent⟩ := sourceRebuildPendingParentChainFrom_pop fullChain
    have poppedChain := sourceRebuildPendingParentChainFrom_frame priorChain poppedParent
    have poppedActive : readSubscript popped (.reference parents) (.integer node) =
        some (sourceRebuildPendingParentFrom .none prior) := by
      simpa only [readSubscript,poppedParent] using activeParent
    have poppedCoverage : ∀ candidate, SourceRebuildUnfinishedPost popped intervals candidate →
        candidate = node ∨ ∃ row ∈ prior, row.2.1 = candidate := by
      intro candidate unfinished
      obtain ⟨row,member,equal⟩ := coverage candidate (sourceRebuildPop_unfinishedPost storage pending.owned pop unfinished)
      rw [split] at member
      rcases List.mem_append.mp member with old | active
      · exact Or.inr ⟨row,old,equal⟩
      · have same : row = (address,node,pre) := by simpa using active
        subst row
        exact Or.inl equal.symm
    have poppedAncestry := sourceRebuildPop_intervalAncestry storage parentTyped pending.owned ancestry pop
    have preparedAncestry := sourceRebuildPrepare_intervalAncestry poppedStorage poppedParentField
      (poppedParent.trans parentTyped) visitedOwned poppedShape poppedAncestry poppedChain poppedActive poppedCoverage prepare
    have poppedRawShape : SourceIntervalPayloadShape popped intervals := by
      intro candidate cell read
      obtain ⟨address,start,post,reference,typed,bounds⟩ := poppedShape candidate cell read
      exact ⟨address,start,post,reference,typed⟩
    have priorCoverage := sourceRebuildPrepare_pendingPostConservation poppedStorage poppedRawShape poppedCoverage prepare
    have preparedRowsEq := sourceRebuildPendingStack_rows_eq preparedPending (sourceRebuildPendingStack_prepare poppedPending prepare)
    have preparedCoverage : ∀ candidate, SourceRebuildUnfinishedPost prepared.heap intervals candidate →
        candidate = node ∨ ∃ row ∈ preparedRows, row.2.1 = candidate := by
      simpa only [preparedRowsEq] using priorCoverage
    have preparedRawShape : SourceIntervalPayloadShape prepared.heap intervals := by
      intro candidate cell read
      obtain ⟨address,start,post,reference,typed,bounds⟩ := preparedShape candidate cell read
      exact ⟨address,start,post,reference,typed⟩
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
    have iteratedAncestry := sourceRebuildScan_intervalAncestry preparedStorage scanRows sameKeys preparedPending
      afterActive preparedShape preparedAncestry cursorOwned cursorTyped currentTyped rootVisited nodeVisited currentKeys scan
    obtain ⟨coveredRows,coveredPending,coveredFinal⟩ := sourceRebuildScan_pendingPostConservation
      preparedStorage preparedPending cursorOwned cursorTyped scanRows.successorField preparedRawShape preparedCoverage scan
    have sameCoveredRows := sourceRebuildPendingStack_rows_eq iteratedPending coveredPending
    have iteratedCoverage : SourceRebuildPendingPostCoverage iterated.heap intervals iteratedRows := by
      simpa only [sameCoveredRows] using coveredFinal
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
      iteratedPending iteratedUnique iteratedOrder iteratedOpen iteratedShape iteratedCoverage iteratedAncestry iteratedKeyRows (maintainedHistory_existingOwner preparedStorage preparedVisitedOwned scanHistory)
      iteratedVisited iteratedKeys (Or.inl rootVisited)

    exact tailHistory

end LNF.Reducible.DfsD3
