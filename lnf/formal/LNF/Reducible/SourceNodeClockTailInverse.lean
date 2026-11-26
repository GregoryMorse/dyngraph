module

public import LNF.Reducible.SourceNodeClockRemovePostData

public section

/-! Actual last fresh-node DFS removal recovers ordinary original clock
    contents and key order. Root/end/range/delete operands are derived from
    current source reads; no chosen after clock or range result is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem nodeClock_pairOrder_erase {order : List Int} {one two : Int}
    (firstAbsent : one ∉ order) (secondAbsent : two ∉ order) :
    (((order ++ [one]) ++ [two]).erase one).erase two = order := by
  induction order with
  | nil => simp
  | cons key rest ih =>
    have first : key ≠ one := by intro same; exact firstAbsent (by simp [same])
    have second : key ≠ two := by intro same; exact secondAbsent (by simp [same])
    have tailFirst : one ∉ rest := fun member => firstAbsent (List.mem_cons_of_mem _ member)
    have tailSecond : two ∉ rest := fun member => secondAbsent (List.mem_cons_of_mem _ member)
    simpa [first,second] using ih tailFirst tailSecond

theorem nodeClock_reverseTail_cancel {data : Int → Option Value} {ending root node : Int}
    (oldEnd : data ending = some (.integer root)) (nextAbsent : data (ending + 1) = none) (lastAbsent : data (ending + 2) = none) :
    (fun key => if key = ending + 2 then none else if key = ending + 1 then none else
      if key = ending then some (.integer root) else
      if key = ending + 2 then some (.integer root) else if key = ending + 1 then some (.integer node) else
      if key = ending then some (.integer node) else data key) = data := by
  funext key
  by_cases last : key = ending + 2
  · subst key; simp [lastAbsent]
  · by_cases next : key = ending + 1
    · subst key; simp [nextAbsent]
    · by_cases atEnd : key = ending
      · subst key; simp [oldEnd,last,next]
      · simp [last,next,atEnd]

theorem sourceRemoveNodeDfs_lastClockData {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    {node root low ending : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (view : SnapshotDictionaryLists before.heap intervals
      (snapshotListDataSet (snapshotListDataSet data node [.integer ending,.integer (ending + 1)]) root [.integer low,.integer (ending + 2)]) (order ++ [node]))
    (absent : data node = none) (orderAbsent : node ∉ order) (rootData : data root = some [.integer low,.integer ending])
    (rootPre : low ≠ ending + 2)
    (reverseTyped : before.heap reverse = some (.dictionary
      (fun key => if key = ending + 2 then some (.integer root) else if key = ending + 1 then some (.integer node) else if key = ending then some (.integer node) else reverseData key)
      ((reverseOrder ++ [ending + 1]) ++ [ending + 2])))
    (reverseEnd : reverseData ending = some (.integer root))
    (reverseNext : reverseData (ending + 1) = none) (reverseLast : reverseData (ending + 2) = none)
    (nextOrderAbsent : ending + 1 ∉ reverseOrder) (lastOrderAbsent : ending + 2 ∉ reverseOrder)
    (run : SourceRemoveNodeDfsRun tree children intervals reverse node before after) :
    SnapshotDictionaryLists after.heap intervals data order ∧ after.heap reverse = some (.dictionary reverseData reverseOrder) := by
  have differentNode : node ≠ root := by intro same; rw [same,rootData] at absent; cases absent
  obtain ⟨originalClock⟩ := storage.core.clock
  have intervalOwned : before.owners intervals = some .intervalDictionary := by
    have same : intervals = originalClock.intervalAddress := Value.reference.inj originalClock.intervalReference
    simpa [same] using originalClock.intervalOwned
  have reverseOwned : before.owners reverse = some .reverseDictionary := by
    have same : reverse = originalClock.reverseAddress := Value.reference.inj originalClock.reverseReference
    simpa [same] using originalClock.reverseOwned
  have different : intervals ≠ reverse := storage_roles_separate before.owners intervals reverse _ _ intervalOwned reverseOwned (by decide)
  obtain ⟨attributes,attributeOrder,treeTyped⟩ := storage.core.fields.attributes
  cases run with
  | @remove edgeHeap nodeRemoved loopHeap firstDeleted secondDeleted afterHeap edgeRoot limitRoot firstRoot secondRoot startEnd limitEnd firstEnd secondEnd startCell limitCell firstCell secondCell edgeArgument edge treeNode startLookup startRead limitRootRead limitLookup limitRead loop firstRootRead firstLookup firstRead firstDelete secondRootRead secondLookup secondRead secondDelete intervalDelete =>
    have edgeStorage := sourceTreeRemoveEdge_maintained storage edge
    have f1 := sourceVirtualTreeRemoveEdge_clockPayloadFrame storage edge
    have f2 := sourceTreeRemoveNode_clockPayloadFrame edgeStorage treeNode
    have treePrefix := maintainedBackendHistory_trans (sourceTreeRemoveEdge_history storage edge) (sourceTreeRemoveNode_history edgeStorage treeNode)
    have nodeTree : nodeRemoved.heap tree = before.heap tree := maintainedHistory_attributeFrame treeTyped treePrefix
    have prefixFrame := storedRegionFrame_trans f1 f2
    have nodeView := nodeClock_intervalData_frame originalClock view prefixFrame
    have nodeReverse := (prefixFrame reverse .reverseDictionary reverseOwned rfl).1.trans reverseTyped
    have nodeData : snapshotListDataSet (snapshotListDataSet data node [.integer ending,.integer (ending + 1)]) root [.integer low,.integer (ending + 2)] node = some [.integer ending,.integer (ending + 1)] := by
      simp [snapshotListDataSet,differentNode]
    obtain ⟨nodeCell,nodeCellRead,nodeCellTyped⟩ := snapshotDictionaryLists_dataRead nodeView nodeData
    have startEqual : startCell = .reference nodeCell := Option.some.inj (startLookup.symm.trans nodeCellRead)
    rw [startEqual] at startRead
    have startEndEqual : startEnd = ending + 1 := by simpa [readSubscript,nodeCellTyped] using startRead.symm
    subst startEnd
    have rootEqual : limitRoot = root := Value.integer.inj (Option.some.inj (limitRootRead.symm.trans
      (by simpa only [readAttribute,nodeTree] using rootRead)))
    subst limitRoot
    have currentRoot : snapshotListDataSet (snapshotListDataSet data node [.integer ending,.integer (ending + 1)]) root [.integer low,.integer (ending + 2)] root = some [.integer low,.integer (ending + 2)] := by
      simp [snapshotListDataSet]
    obtain ⟨rootCell,rootCellRead,rootCellTyped⟩ := snapshotDictionaryLists_dataRead nodeView currentRoot
    have limitCellEqual : limitCell = .reference rootCell := Option.some.inj (limitLookup.symm.trans rootCellRead)
    rw [limitCellEqual] at limitRead
    have limitEndEqual : limitEnd = ending + 2 := by simpa [readSubscript,rootCellTyped] using limitRead.symm
    subst limitEnd
    have nodeStorage := sourceTreeRemoveNode_maintained edgeStorage treeNode
    have event : (fun key => if key = ending + 2 then some (Value.integer root) else if key = ending + 1 then some (Value.integer node) else if key = ending then some (Value.integer node) else reverseData key) (ending + 2) = some (.integer root) := by simp
    have targetPresent : (fun key => if key = ending + 2 then some (Value.integer root) else if key = ending + 1 then some (Value.integer node) else if key = ending then some (Value.integer node) else reverseData key) ((ending + 2) - 2) ≠ none := by
      have arithmetic : (ending + 2) - 2 = ending := by omega
      have differentLast : ending ≠ ending + 2 := by omega
      simp [arithmetic,differentLast]
    have loopRun : SourceRemoveNodeRangeLoop intervals reverse ((ending + 2) + 1) (ending + 2) nodeRemoved.heap loopHeap := by
      simpa only [Int.add_assoc,Int.reduceAdd] using loop
    have loopData := nodeClock_lastRange_data nodeStorage nodeView currentRoot rootPre nodeReverse event targetPresent loopRun
    have arithmetic : (ending + 2) - 2 = ending := by omega
    simp only [arithmetic] at loopData
    have loopTree : loopHeap tree = before.heap tree := maintainedHistory_attributeFrame treeTyped
      (maintainedBackendHistory_trans treePrefix (sourceRemoveNodeRangeLoop_history nodeStorage loop))
    have firstRootEqual : firstRoot = root := Value.integer.inj (Option.some.inj (firstRootRead.symm.trans
      (by simpa only [readAttribute,loopTree] using rootRead)))
    subst firstRoot
    have loopRoot : snapshotListDataSet
        (snapshotListDataSet (snapshotListDataSet data node [.integer ending,.integer (ending + 1)]) root [.integer low,.integer (ending + 2)]) root [.integer low,.integer ending] root = some [.integer low,.integer ending] := by
      simp [snapshotListDataSet]
    obtain ⟨firstRootCell,firstRootCellRead,firstRootCellTyped⟩ := snapshotDictionaryLists_dataRead loopData.1 loopRoot
    have firstCellEqual : firstCell = .reference firstRootCell := Option.some.inj (firstLookup.symm.trans firstRootCellRead)
    rw [firstCellEqual] at firstRead
    have firstEndEqual : firstEnd = ending := by simpa [readSubscript,firstRootCellTyped] using firstRead.symm
    subst firstEnd
    have firstView := snapshotDictionaryLists_otherDelete loopData.1 different firstDelete
    have firstReverse : firstDeleted reverse = some (.dictionary
      (fun key => if key = ending + 1 then none else if key = ending then some (.integer root) else
        if key = ending + 2 then some (.integer root) else if key = ending + 1 then some (.integer node) else if key = ending then some (.integer node) else reverseData key)
      (((reverseOrder ++ [ending + 1]) ++ [ending + 2]).erase (ending + 1))) := by
      rw [dictionaryDelete_result loopData.2 firstDelete]
      exact replaceObject_at _ _ _
    have firstTree : firstDeleted tree = before.heap tree :=
      (dictionaryMutation_attributeObjectFrame (loopTree.trans treeTyped) (dictionaryDelete_mutation firstDelete)).trans loopTree
    have secondRootEqual : secondRoot = root := Value.integer.inj (Option.some.inj (secondRootRead.symm.trans
      (by simpa only [readAttribute,firstTree] using rootRead)))
    subst secondRoot
    obtain ⟨secondRootCell,secondRootCellRead,secondRootCellTyped⟩ := snapshotDictionaryLists_dataRead firstView loopRoot
    have secondCellEqual : secondCell = .reference secondRootCell := Option.some.inj (secondLookup.symm.trans secondRootCellRead)
    rw [secondCellEqual] at secondRead
    have secondEndEqual : secondEnd = ending := by simpa [readSubscript,secondRootCellTyped] using secondRead.symm
    subst secondEnd
    have secondView := snapshotDictionaryLists_otherDelete firstView different secondDelete
    have secondReverse : secondDeleted reverse = some (.dictionary
      (fun key => if key = ending + 2 then none else if key = ending + 1 then none else if key = ending then some (.integer root) else
        if key = ending + 2 then some (.integer root) else if key = ending + 1 then some (.integer node) else if key = ending then some (.integer node) else reverseData key)
      ((((reverseOrder ++ [ending + 1]) ++ [ending + 2]).erase (ending + 1)).erase (ending + 2))) := by
      rw [dictionaryDelete_result firstReverse secondDelete]
      exact replaceObject_at _ _ _
    have cancelledReverse : secondDeleted reverse = some (.dictionary reverseData reverseOrder) := by
      simpa only [nodeClock_reverseTail_cancel reverseEnd reverseNext reverseLast,
        nodeClock_pairOrder_erase nextOrderAbsent lastOrderAbsent] using secondReverse
    have removed := snapshotDictionaryLists_delete secondView intervalDelete
    have content : (fun current => if current = node then none else
        snapshotListDataSet (snapshotListDataSet (snapshotListDataSet data node [.integer ending,.integer (ending + 1)]) root [.integer low,.integer (ending + 2)]) root [.integer low,.integer ending] current) = data := by
      funext current
      by_cases atNode : current = node
      · subst current; simp [absent]
      · by_cases atRoot : current = root
        · subst current; simp [snapshotListDataSet,Ne.symm differentNode,rootData]
        · simp [snapshotListDataSet,atNode,atRoot]
    have finalView : SnapshotDictionaryLists afterHeap intervals data order := by
      simpa only [content,list_append_erase_fresh orderAbsent] using removed
    exact ⟨finalView,(dictionaryDelete_addressFrame intervalDelete (Ne.symm different)).trans cancelledReverse⟩

theorem sourceAddRemoveFreshNodeDfs_clockData {before added after : OwnedHeap} {tree children intervals reverse graph childCell intervalCell : Nat}
    {node root low ending : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (view : SnapshotDictionaryLists before.heap intervals data order) (absent : data node = none) (orderAbsent : node ∉ order)
    (rootData : data root = some [.integer low,.integer ending]) (rootPre : low ≠ ending + 2)
    (reverseTyped : before.heap reverse = some (.dictionary reverseData reverseOrder))
    (reverseEnd : reverseData ending = some (.integer root))
    (reverseNext : reverseData (ending + 1) = none) (reverseLast : reverseData (ending + 2) = none)
    (nextOrderAbsent : ending + 1 ∉ reverseOrder) (lastOrderAbsent : ending + 2 ∉ reverseOrder)
    (add : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before added)
    (remove : SourceRemoveNodeDfsRun tree children intervals reverse node added after) :
    SnapshotDictionaryLists after.heap intervals data order ∧ after.heap reverse = before.heap reverse := by
  have addedData := sourceAddNodeDfs_clockData storage rootRead view absent rootData reverseTyped reverseEnd reverseNext reverseLast add
  obtain ⟨attributes,attributeOrder,treeTyped⟩ := storage.core.fields.attributes
  have treeFrame := sourceAddNodeDfs_attributeFrame storage treeTyped add
  have rootCurrent : readAttribute added.heap (.reference tree) "virtual_root" = some (.integer root) := by
    simpa only [readAttribute,treeFrame] using rootRead
  have removed := sourceRemoveNodeDfs_lastClockData (sourceAddNodeDfs_maintained storage add) rootCurrent addedData.1 absent orderAbsent rootData rootPre
    addedData.2 reverseEnd reverseNext reverseLast nextOrderAbsent lastOrderAbsent remove
  exact ⟨removed.1,removed.2.trans reverseTyped.symm⟩

theorem sourceJointCallerConstructor_freshDfsClockData {origin initialized before added after : OwnedHeap} {layout : SourceRedSeqStateLayout} {initialRoot : Int} {childCell intervalCell : Nat}
    {node root low ending : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout initialRoot origin initialized)
    (updates : SourceJointCallerWholeInsertionHistory layout initialized before)
    (rootRead : readAttribute before.heap (.reference layout.dfs.tree) "virtual_root" = some (.integer root))
    (view : SnapshotDictionaryLists before.heap layout.intervals data order) (absent : data node = none) (orderAbsent : node ∉ order)
    (rootData : data root = some [.integer low,.integer ending]) (rootPre : low ≠ ending + 2)
    (reverseTyped : before.heap layout.reverse = some (.dictionary reverseData reverseOrder))
    (reverseEnd : reverseData ending = some (.integer root))
    (reverseNext : reverseData (ending + 1) = none) (reverseLast : reverseData (ending + 2) = none)
    (nextOrderAbsent : ending + 1 ∉ reverseOrder) (lastOrderAbsent : ending + 2 ∉ reverseOrder)
    (add : SourceAddNodeDfsRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse node childCell intervalCell before added)
    (remove : SourceRemoveNodeDfsRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse node added after) :
    SnapshotDictionaryLists after.heap layout.intervals data order ∧ after.heap layout.reverse = before.heap layout.reverse := by
  have memory := sourceJointCallerConstructorWholeInsertion_current live init updates
  exact sourceAddRemoveFreshNodeDfs_clockData (callerGraphStorage_successors memory.storage)
    rootRead view absent orderAbsent rootData rootPre reverseTyped reverseEnd reverseNext reverseLast
    nextOrderAbsent lastOrderAbsent add remove

end LNF.Reducible.DfsD3
