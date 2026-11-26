module

import LNF.Reducible.SourceRebuildWhileConstructedConsistency
public import LNF.Reducible.SourceRebuildScanAcyclic

public section

/-! Reverse incidence from the actual seed through the complete finite
    native rebuild. Prepare supplies unchanged row data via executed frames;
    scan supplies reverse incidence, and final tuple allocation frames the rows.
    No AFTER row invariant or SourceOuterMemory is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildWhile_parentAcyclic {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots allsources stack visited : Nat}
    {root time finalTime : Int} {previous : List Value} {pendingRows : List RebuildPendingRow}
    {pendingNode : Option Int} {childData : Int → Option (List Value)}
    {parentData : Int → Option Value} {childOrder parentOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (header : SourceRebuildNativeHeader before tree children parents roots root)
    (view : SnapshotDictionaryLists before.heap children childData childOrder)
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (sameKeys : SnapshotSameChildParentKeys childData parentData)
    (consistent : SnapshotChildParentConsistency childData parentData)
    (unique : SnapshotUniqueChildLists childData)
    (reverseIncidence : SnapshotParentChildReverse childData parentData)
    (ranked : SnapshotParentRank parentData)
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
      SourceRebuildConstructedKeys childAfter root current none ∧
      SnapshotChildParentConsistency childAfter parentAfter ∧
      SnapshotUniqueChildLists childAfter ∧
      SnapshotParentChildReverse childAfter parentAfter ∧ SnapshotParentRank parentAfter := by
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
      by simpa only [noPending] using keys,consistent,unique,reverseIncidence,ranked⟩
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
        iteratedPending,iteratedKeyRows,iteratedView,iteratedParent,iteratedVisited,iteratedSame,iteratedKeys,iteratedConsistent,iteratedUnique,iteratedReverse,iteratedRank⟩ :=
      sourceRebuildScan_parentAcyclic preparedStorage scanRows sameKeys consistent unique reverseIncidence ranked preparedPending preparedKeyRows
        cursorOwned cursorTyped currentTyped rootVisited nodeVisited currentKeys scan
    have scanHistory := sourceRebuildScan_history preparedStorage scan
    have preparedVisitedOwned : prepared.owners visited = some (.privateStorage 3) :=
      maintainedHistory_existingOwner poppedStorage visitedOwned prepareHistory
    exact ih (maintainedHistory_projection preparedStorage scanHistory)
      (sourceRebuildNativeHeader_history preparedHeader scanHistory) iteratedView iteratedParent iteratedSame
      iteratedConsistent iteratedUnique iteratedReverse iteratedRank
      iteratedPending iteratedKeyRows (maintainedHistory_existingOwner preparedStorage preparedVisitedOwned scanHistory)
      iteratedVisited iteratedKeys (Or.inl rootVisited)

private theorem seedNativeConsistency {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    SnapshotChildParentConsistency (fun key => if key = root then some [] else none)
      (fun key => if key = root then some .none else none) ∧
    SnapshotUniqueChildLists (fun key => if key = root then some [] else none) := by
  cases run with
  | seed tree clock => exact (sourceTreeConstructor_childParentConsistency tree).2.2

theorem sourceRebuildSeed_parentAcyclic {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    SnapshotDictionaryLists after.heap layout.successors (fun key => if key = root then some [] else none) [root] ∧
    after.heap layout.parents = some (.dictionary (fun key => if key = root then some .none else none) [root]) ∧
    SnapshotParentChildReverse (fun key => if key = root then some [] else none)
      (fun key => if key = root then some .none else none) ∧
    SnapshotParentRank (fun key => if key = root then some .none else none) := by
  obtain ⟨_,view,parents,_⟩ := sourceBackendSeed_nativeKeyRows run
  refine ⟨view,parents,?_,?_⟩
  · intro target source actual
    by_cases same : target = root <;> simp [same] at actual
  · refine ⟨fun _ => 0,?_⟩
    intro child parent actual
    by_cases same : child = root <;> simp [same] at actual

theorem sourceWholeRebuild_parentAcyclic {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none
      before after) :
    ∃ childAfter parentAfter childOrderAfter parentOrderAfter current,
      SnapshotDictionaryLists after.heap layout.successors childAfter childOrderAfter ∧
      after.heap layout.parents = some (.dictionary parentAfter parentOrderAfter) ∧
      after.heap visited = some (.set current) ∧
      SnapshotSameChildParentKeys childAfter parentAfter ∧
      SourceRebuildConstructedKeys childAfter 0 current none ∧
      SnapshotChildParentConsistency childAfter parentAfter ∧
      SnapshotUniqueChildLists childAfter ∧
      SnapshotParentChildReverse childAfter parentAfter ∧ SnapshotParentRank parentAfter := by
  cases run with
  | rebuild setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    obtain ⟨tuple,header,view,parentTyped,sameKeys,pending,keyRows,visitedOwned,visitedTyped,keys⟩ :=
      sourceRebuildSeed_constructedKeys live setup seed
    obtain ⟨consistent,unique⟩ := seedNativeConsistency seed
    obtain ⟨_,_,reverseIncidence,ranked⟩ := sourceRebuildSeed_parentAcyclic seed
    obtain ⟨childAfter,parentAfter,childOrderAfter,parentOrderAfter,current,
        finalView,finalParents,finalVisited,finalSame,finalKeys,finalConsistent,finalUnique,finalReverse,finalRank⟩ :=
      sourceRebuildWhile_parentAcyclic storage header view parentTyped sameKeys consistent unique reverseIncidence ranked
        pending keyRows visitedOwned visitedTyped keys (Or.inr rfl) loop
    exact ⟨childAfter,parentAfter,childOrderAfter,parentOrderAfter,current,
      snapshotDictionaryLists_existingFrame finalView (allocateOwned_existingObjects returnTuple),
      (allocateOwned_existingObjects returnTuple _ _ finalParents).trans finalParents,
      (allocateOwned_existingObjects returnTuple _ _ finalVisited).trans finalVisited,
      finalSame,finalKeys,finalConsistent,finalUnique,finalReverse,finalRank⟩

end LNF.Reducible.DfsD3
