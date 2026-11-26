module

public import LNF.Reducible.SourceNodeClockThreeRangeData

public section

/-! Actual first removal in [a,b]. Its three range events and current root-end
    deletes leave exactly the one-fresh-node clock for b, including key order. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def freshNodeClockData (data : Int → Option (List Value)) (node root low ending : Int) : Int → Option (List Value) :=
  snapshotListDataSet (snapshotListDataSet data node [.integer ending,.integer (ending + 1)]) root [.integer low,.integer (ending + 2)]

@[expose] def freshNodeReverseData (data : Int → Option Value) (node root ending : Int) : Int → Option Value :=
  fun key => if key = ending + 2 then some (.integer root) else if key = ending + 1 then some (.integer node)
    else if key = ending then some (.integer node) else data key

theorem nodeClock_firstOrder_erase {order : List Int} {one two : Int} (absent : one ∉ order) :
    ((order ++ [one]) ++ [two]).erase one = order ++ [two] := by
  induction order with
  | nil => simp
  | cons key rest ih =>
    have different : key ≠ one := by intro same; exact absent (by simp [same])
    have tailAbsent : one ∉ rest := fun member => absent (List.mem_cons_of_mem _ member)
    simpa [different] using ih tailAbsent

theorem sourceRemoveNodeDfs_firstOfTwoClockData {before after : OwnedHeap} {tree children intervals reverse graph : Nat}
    {one two root low ending : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (view : SnapshotDictionaryLists before.heap intervals
      (freshNodeClockData (freshNodeClockData data one root low ending) two root low (ending + 2)) ((order ++ [one]) ++ [two]))
    (differentNodes : one ≠ two) (firstAbsent : data one = none) (secondAbsent : data two = none)
    (firstOrderAbsent : one ∉ order) (rootData : data root = some [.integer low,.integer ending])
    (rootPre : low ≠ ending + 4)
    (reverseTyped : before.heap reverse = some (.dictionary
      (freshNodeReverseData (freshNodeReverseData reverseData one root ending) two root (ending + 2))
      ((((reverseOrder ++ [ending + 1]) ++ [ending + 2]) ++ [(ending + 2) + 1]) ++ [(ending + 2) + 2])))
    (thirdAbsentEntry : reverseData (ending + 3) = none) (fourthAbsentEntry : reverseData (ending + 4) = none)
    (thirdOrderAbsent : ending + 3 ∉ reverseOrder) (fourthOrderAbsent : ending + 4 ∉ reverseOrder)
    (run : SourceRemoveNodeDfsRun tree children intervals reverse one before after) :
    SnapshotDictionaryLists after.heap intervals (freshNodeClockData data two root low ending) (order ++ [two]) ∧
    after.heap reverse = some (.dictionary (freshNodeReverseData reverseData two root ending) ((reverseOrder ++ [ending + 1]) ++ [ending + 2])) := by
  have firstNotRoot : one ≠ root := by intro same; rw [same,rootData] at firstAbsent; cases firstAbsent
  have secondNotRoot : two ≠ root := by intro same; rw [same,rootData] at secondAbsent; cases secondAbsent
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
    let initialData := freshNodeClockData (freshNodeClockData data one root low ending) two root low (ending + 2)
    let initialReverse := freshNodeReverseData (freshNodeReverseData reverseData one root ending) two root (ending + 2)
    let initialOrder := (((reverseOrder ++ [ending + 1]) ++ [ending + 2]) ++ [(ending + 2) + 1]) ++ [(ending + 2) + 2]
    have nodeData : initialData one = some [.integer ending,.integer (ending + 1)] := by
      simp [initialData,freshNodeClockData,snapshotListDataSet,firstNotRoot,differentNodes]
    obtain ⟨nodeCell,nodeCellRead,nodeCellTyped⟩ := snapshotDictionaryLists_dataRead nodeView nodeData
    have startEqual : startCell = .reference nodeCell := Option.some.inj (startLookup.symm.trans nodeCellRead)
    rw [startEqual] at startRead
    have startEndEqual : startEnd = ending + 1 := by simpa [readSubscript,nodeCellTyped] using startRead.symm
    subst startEnd
    have rootEqual : limitRoot = root := Value.integer.inj (Option.some.inj (limitRootRead.symm.trans
      (by simpa only [readAttribute,nodeTree] using rootRead)))
    subst limitRoot
    have currentRoot : initialData root = some [.integer low,.integer (ending + 4)] := by
      simp [initialData,freshNodeClockData,snapshotListDataSet,Int.add_assoc]
    obtain ⟨rootCell,rootCellRead,rootCellTyped⟩ := snapshotDictionaryLists_dataRead nodeView currentRoot
    have limitCellEqual : limitCell = .reference rootCell := Option.some.inj (limitLookup.symm.trans rootCellRead)
    rw [limitCellEqual] at limitRead
    have limitEndEqual : limitEnd = ending + 4 := by simpa [readSubscript,rootCellTyped] using limitRead.symm
    subst limitEnd
    have nodeStorage := sourceTreeRemoveNode_maintained edgeStorage treeNode
    have secondData : initialData two = some [.integer (ending + 2),.integer ((ending + 2) + 1)] := by
      simp [initialData,freshNodeClockData,snapshotListDataSet,secondNotRoot]
    have event1 : initialReverse (ending + 2) = some (.integer two) := by
      have ne1 : ending + 2 ≠ (ending + 2) + 1 := by omega
      have ne2 : ending + 2 ≠ (ending + 2) + 2 := by omega
      simp [initialReverse,freshNodeReverseData,ne1,ne2]
    have event2 : initialReverse ((ending + 2) + 1) = some (.integer two) := by
      have ne : (ending + 2) + 1 ≠ (ending + 2) + 2 := by omega
      simp [initialReverse,freshNodeReverseData,ne]
    have event3 : initialReverse ((ending + 2) + 2) = some (.integer root) := by simp [initialReverse,freshNodeReverseData]
    have present1 : initialReverse ((ending + 2) - 2) ≠ none := by
      have eq : (ending + 2) - 2 = ending := by omega
      have ne1 : ending ≠ (ending + 2) + 2 := by omega
      have ne2 : ending ≠ (ending + 2) + 1 := by omega
      have ne3 : ending ≠ ending + 2 := by omega
      have ne4 : ending ≠ ending + 1 := by omega
      simp [initialReverse,freshNodeReverseData,eq,ne1,ne2,ne3,ne4]
    have present2 : initialReverse ((ending + 2) - 1) ≠ none := by
      have eq : (ending + 2) - 1 = ending + 1 := by omega
      have ne1 : ending + 1 ≠ (ending + 2) + 2 := by omega
      have ne2 : ending + 1 ≠ (ending + 2) + 1 := by omega
      have ne3 : ending + 1 ≠ ending + 2 := by omega
      simp [initialReverse,freshNodeReverseData,eq,ne1,ne2,ne3]
    have range : SourceRemoveNodeRangeLoop intervals reverse ((ending + 2) + 3) (ending + 2) nodeRemoved.heap loopHeap := by
      simpa only [Int.add_assoc,Int.reduceAdd] using loop
    have rootForRange : initialData root = some [.integer low,.integer ((ending + 2) + 2)] := by
      simpa only [Int.add_assoc,Int.reduceAdd] using currentRoot
    have loopData := nodeClock_threeRange_data nodeStorage nodeView secondNotRoot secondData rootForRange
      (by simpa only [Int.add_assoc,Int.reduceAdd] using rootPre) nodeReverse event1 event2 event3 present1 present2 range
    have arith1 : (ending + 2) - 2 = ending := by omega
    have arith2 : (ending + 2) - 1 = ending + 1 := by omega
    simp only [arith1,arith2] at loopData
    let shiftedData := snapshotListDataSet (snapshotListDataSet (snapshotListDataSet initialData two
      [.integer ending,.integer ((ending + 2) + 1)]) two [.integer ending,.integer (ending + 1)]) root [.integer low,.integer (ending + 2)]
    let shiftedReverse := fun key => if key = ending + 2 then some (Value.integer root) else if key = ending + 1 then some (.integer two)
      else if key = ending then some (.integer two) else initialReverse key
    have loopView : SnapshotDictionaryLists loopHeap intervals shiftedData ((order ++ [one]) ++ [two]) := loopData.1
    have loopReverse : loopHeap reverse = some (.dictionary shiftedReverse initialOrder) := loopData.2
    have loopTree : loopHeap tree = before.heap tree := maintainedHistory_attributeFrame treeTyped
      (maintainedBackendHistory_trans treePrefix (sourceRemoveNodeRangeLoop_history nodeStorage loop))
    have firstRootEqual : firstRoot = root := Value.integer.inj (Option.some.inj (firstRootRead.symm.trans
      (by simpa only [readAttribute,loopTree] using rootRead)))
    subst firstRoot
    have loopRoot : shiftedData root = some [.integer low,.integer (ending + 2)] := by simp [shiftedData,snapshotListDataSet]
    obtain ⟨firstRootCell,firstRootCellRead,firstRootCellTyped⟩ := snapshotDictionaryLists_dataRead loopView loopRoot
    have firstCellEqual : firstCell = .reference firstRootCell := Option.some.inj (firstLookup.symm.trans firstRootCellRead)
    rw [firstCellEqual] at firstRead
    have firstEndEqual : firstEnd = ending + 2 := by simpa [readSubscript,firstRootCellTyped] using firstRead.symm
    subst firstEnd
    have firstView := snapshotDictionaryLists_otherDelete loopView different firstDelete
    have firstReverse : firstDeleted reverse = some (.dictionary
      (fun key => if key = (ending + 2) + 1 then none else shiftedReverse key) (initialOrder.erase ((ending + 2) + 1))) := by
      rw [dictionaryDelete_result loopReverse firstDelete]
      exact replaceObject_at _ _ _
    have firstTree : firstDeleted tree = before.heap tree :=
      (dictionaryMutation_attributeObjectFrame (loopTree.trans treeTyped) (dictionaryDelete_mutation firstDelete)).trans loopTree
    have secondRootEqual : secondRoot = root := Value.integer.inj (Option.some.inj (secondRootRead.symm.trans
      (by simpa only [readAttribute,firstTree] using rootRead)))
    subst secondRoot
    obtain ⟨secondRootCell,secondRootCellRead,secondRootCellTyped⟩ := snapshotDictionaryLists_dataRead firstView loopRoot
    have secondCellEqual : secondCell = .reference secondRootCell := Option.some.inj (secondLookup.symm.trans secondRootCellRead)
    rw [secondCellEqual] at secondRead
    have secondEndEqual : secondEnd = ending + 2 := by simpa [readSubscript,secondRootCellTyped] using secondRead.symm
    subst secondEnd
    have secondView := snapshotDictionaryLists_otherDelete firstView different secondDelete
    have secondReverse : secondDeleted reverse = some (.dictionary
      (fun key => if key = (ending + 2) + 2 then none else if key = (ending + 2) + 1 then none else shiftedReverse key)
      ((initialOrder.erase ((ending + 2) + 1)).erase ((ending + 2) + 2))) := by
      rw [dictionaryDelete_result firstReverse secondDelete]
      exact replaceObject_at _ _ _
    have cancelled : (fun key => if key = (ending + 2) + 2 then none else if key = (ending + 2) + 1 then none else shiftedReverse key)
        = freshNodeReverseData reverseData two root ending := by
      funext key
      by_cases fourth : key = (ending + 2) + 2
      · subst key
        have n1 : (ending + 2) + 2 ≠ ending + 2 := by omega
        have n2 : (ending + 2) + 2 ≠ ending + 1 := by omega
        have n3 : (ending + 2) + 2 ≠ ending := by omega
        simp only [ite_true,freshNodeReverseData,ite_eq_right n1,ite_eq_right n2,ite_eq_right n3]
        simpa only [Int.add_assoc,Int.reduceAdd] using fourthAbsentEntry.symm
      · by_cases third : key = (ending + 2) + 1
        · subst key
          have n1 : (ending + 2) + 1 ≠ ending + 2 := by omega
          have n2 : (ending + 2) + 1 ≠ ending + 1 := by omega
          have n3 : (ending + 2) + 1 ≠ ending := by omega
          simp only [ite_eq_right fourth,ite_true,freshNodeReverseData,ite_eq_right n1,ite_eq_right n2,ite_eq_right n3]
          simpa only [Int.add_assoc,Int.reduceAdd] using thirdAbsentEntry.symm
        · by_cases atRoot : key = ending + 2
          · subst key; simp [shiftedReverse,freshNodeReverseData,fourth,third]
          · by_cases atPost : key = ending + 1
            · subst key; simp [shiftedReverse,freshNodeReverseData,fourth,third,atRoot]
            · by_cases atPre : key = ending
              · subst key; simp [shiftedReverse,freshNodeReverseData,fourth,third,atRoot,atPost]
              · simp [shiftedReverse,initialReverse,freshNodeReverseData,fourth,third,atRoot,atPost,atPre]
    have thirdAbsent : (ending + 2) + 1 ∉ (reverseOrder ++ [ending + 1]) ++ [ending + 2] := by
      have n1 : (ending + 2) + 1 ≠ ending + 1 := by omega
      have n2 : (ending + 2) + 1 ≠ ending + 2 := by omega
      simpa [Int.add_assoc,Int.reduceAdd,n1,n2] using thirdOrderAbsent
    have fourthAbsent : (ending + 2) + 2 ∉ (reverseOrder ++ [ending + 1]) ++ [ending + 2] := by
      have n1 : (ending + 2) + 2 ≠ ending + 1 := by omega
      have n2 : (ending + 2) + 2 ≠ ending + 2 := by omega
      simpa [Int.add_assoc,Int.reduceAdd,n1,n2] using fourthOrderAbsent
    have cancelledReverse : secondDeleted reverse = some (.dictionary (freshNodeReverseData reverseData two root ending) ((reverseOrder ++ [ending + 1]) ++ [ending + 2])) := by
      simpa only [cancelled,initialOrder,nodeClock_pairOrder_erase thirdAbsent fourthAbsent] using secondReverse
    have removed := snapshotDictionaryLists_delete secondView intervalDelete
    have content : (fun current => if current = one then none else shiftedData current) = freshNodeClockData data two root low ending := by
      funext current
      by_cases atFirst : current = one
      · subst current; simp [freshNodeClockData,snapshotListDataSet,firstNotRoot,differentNodes,firstAbsent]
      · by_cases atRoot : current = root
        · subst current; simp [shiftedData,freshNodeClockData,snapshotListDataSet,atFirst]
        · by_cases atSecond : current = two
          · subst current; simp [shiftedData,freshNodeClockData,snapshotListDataSet,atFirst,atRoot]
          · simp [shiftedData,initialData,freshNodeClockData,snapshotListDataSet,atFirst,atRoot,atSecond]
    have finalView : SnapshotDictionaryLists afterHeap intervals (freshNodeClockData data two root low ending) (order ++ [two]) := by
      simpa only [content,nodeClock_firstOrder_erase firstOrderAbsent] using removed
    exact ⟨finalView,(dictionaryDelete_addressFrame intervalDelete (Ne.symm different)).trans cancelledReverse⟩

end LNF.Reducible.DfsD3
