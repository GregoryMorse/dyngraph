module

public import LNF.Reducible.SourceNodeClockTailInverse

public section

/-! The actual three-event range when the first of two fresh nodes is removed.
    Branches, repeated current reads, slot values and reverse writes are derived
    from ordinary before clocks; no range output certificate is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem nodeClock_removePre_data {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {node ending index : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (view : SnapshotDictionaryLists before.heap intervals data order)
    (nodeData : data node = some [.integer index,.integer ending])
    (typed : before.heap reverse = some (.dictionary reverseData reverseOrder))
    (event : reverseData index = some (.integer node)) (targetPresent : reverseData (index - 2) ≠ none)
    (run : SourceRemoveNodeClockStep intervals reverse index before.heap after) :
    SnapshotDictionaryLists after intervals (snapshotListDataSet data node [.integer (index - 2),.integer ending]) order ∧
    after reverse = some (.dictionary (fun key => if key = index - 2 then some (.integer node) else reverseData key) reverseOrder) := by
  obtain ⟨clock⟩ := storage.core.clock
  have intervalOwned : before.owners intervals = some .intervalDictionary := by
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    simpa [same] using clock.intervalOwned
  have reverseOwned : before.owners reverse = some .reverseDictionary := by
    have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
    simpa [same] using clock.reverseOwned
  have different : intervals ≠ reverse := storage_roles_separate before.owners intervals reverse _ _ intervalOwned reverseOwned (by decide)
  obtain ⟨nodeCell,nodeRead,nodeTyped⟩ := snapshotDictionaryLists_dataRead view nodeData
  cases run with
  | @preorder found augmentedNode stamp cell augmentedCell value slotted afterHeap foundRead lookup guard augmentedNodeRead augmentedLookup stampRead slot rhs write =>
    have augmentedEqual : augmentedNode = node := by simpa [readSubscript,typed,event] using augmentedNodeRead.symm
    subst augmentedNode
    have cellEqual : augmentedCell = .reference nodeCell := Option.some.inj (augmentedLookup.symm.trans nodeRead)
    rw [cellEqual] at stampRead slot
    have stampEqual : stamp = index := by simpa [readSubscript,nodeTyped] using stampRead.symm
    subst stamp
    have changed := nodeClock_slotData clock view nodeData nodeRead slot
    have reverseFrame := arrayMutation_dictionary _ _ (arraySet_mutation slot) _ _ _ typed
    have valueEqual : value = .integer node := by simpa [readSubscript,reverseFrame,typed,event] using rhs.symm
    subst value
    have reverseResult := dictionaryWrite_dictionary slotted after reverse reverseData reverseOrder (index - 2) (.integer node)
      (reverseFrame.trans typed) write
    simp only [targetPresent,ite_false] at reverseResult
    exact ⟨by simpa using snapshotDictionaryLists_otherWrite changed different write,reverseResult⟩
  | @postorder found augmentedNode preorder stamp cell augmentedCell value slotted afterHeap foundRead lookup guardRead guard augmentedNodeRead augmentedLookup stampRead slot rhs write =>
    have foundEqual : found = node := by simpa [readSubscript,typed,event] using foundRead.symm
    subst found
    have cellEqual : cell = .reference nodeCell := Option.some.inj (lookup.symm.trans nodeRead)
    rw [cellEqual] at guardRead
    have equal : preorder = index := by simpa [readSubscript,nodeTyped] using guardRead.symm
    exact False.elim (guard equal)

theorem nodeClock_threeRange_data {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {node root low index : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (view : SnapshotDictionaryLists before.heap intervals data order)
    (different : node ≠ root)
    (nodeData : data node = some [.integer index,.integer (index + 1)])
    (rootData : data root = some [.integer low,.integer (index + 2)]) (rootPre : low ≠ index + 2)
    (typed : before.heap reverse = some (.dictionary reverseData reverseOrder))
    (preEvent : reverseData index = some (.integer node))
    (postEvent : reverseData (index + 1) = some (.integer node))
    (rootEvent : reverseData (index + 2) = some (.integer root))
    (firstTarget : reverseData (index - 2) ≠ none) (secondTarget : reverseData (index - 1) ≠ none)
    (run : SourceRemoveNodeRangeLoop intervals reverse (index + 3) index before.heap after) :
    SnapshotDictionaryLists after intervals
      (snapshotListDataSet (snapshotListDataSet (snapshotListDataSet data node [.integer (index - 2),.integer (index + 1)])
        node [.integer (index - 2),.integer (index - 1)]) root [.integer low,.integer index]) order ∧
    after reverse = some (.dictionary
      (fun key => if key = index then some (.integer root) else if key = index - 1 then some (.integer node)
        else if key = index - 2 then some (.integer node) else reverseData key) reverseOrder) := by
  cases run with
  | done heap finished => omega
  | @step start beforeHeap first afterHeap continues head tail =>
    have firstData := nodeClock_removePre_data storage view nodeData typed preEvent firstTarget head
    have firstStorage := maintainedHistory_projection storage (sourceRemoveNodeClockStep_history storage head)
    cases tail with
    | done heap finished => omega
    | @step secondIndex firstHeap second afterHeap continues secondHead secondTail =>
      have secondNode : snapshotListDataSet data node [.integer (index - 2),.integer (index + 1)] node = some [.integer (index - 2),.integer (index + 1)] := by simp [snapshotListDataSet]
      have secondEvent : (fun key => if key = index - 2 then some (Value.integer node) else reverseData key) (index + 1) = some (.integer node) := by
        have ne : index + 1 ≠ index - 2 := by omega
        simp [ne,postEvent]
      have secondPresent : (fun key => if key = index - 2 then some (Value.integer node) else reverseData key) ((index + 1) - 2) ≠ none := by
        have eq : (index + 1) - 2 = index - 1 := by omega
        have ne : index - 1 ≠ index - 2 := by omega
        simpa [eq,ne] using secondTarget
      have secondData := nodeClock_removeRootPost_data firstStorage firstData.1 secondNode (by omega)
        firstData.2 secondEvent secondPresent secondHead
      have secondStorage := maintainedHistory_projection firstStorage (sourceRemoveNodeClockStep_history firstStorage secondHead)
      cases secondTail with
      | done heap finished => omega
      | @step thirdIndex secondHeap third afterHeap continues thirdHead thirdTail =>
        have stepEq : (index + 1) - 2 = index - 1 := by omega
        simp only [stepEq] at secondData
        have thirdRoot : snapshotListDataSet (snapshotListDataSet data node [.integer (index - 2),.integer (index + 1)])
            node [.integer (index - 2),.integer (index - 1)] root = some [.integer low,.integer (index + 2)] := by
          simpa [snapshotListDataSet,Ne.symm different] using rootData
        have thirdEvent : (fun key => if key = index - 1 then some (Value.integer node) else
            if key = index - 2 then some (.integer node) else reverseData key) ((index + 1) + 1) = some (.integer root) := by
          have arithmetic : (index + 1) + 1 = index + 2 := by omega
          have ne1 : index + 2 ≠ index - 1 := by omega
          have ne2 : index + 2 ≠ index - 2 := by omega
          simp [arithmetic,ne1,ne2,rootEvent]
        have thirdPresent : (fun key => if key = index - 1 then some (Value.integer node) else
            if key = index - 2 then some (.integer node) else reverseData key) (((index + 1) + 1) - 2) ≠ none := by
          have arithmetic : ((index + 1) + 1) - 2 = index := by omega
          have ne1 : index ≠ index - 1 := by omega
          have ne2 : index ≠ index - 2 := by omega
          simp [arithmetic,ne1,ne2,preEvent]
        have thirdIndexEq : (index + 1) + 1 = index + 2 := by omega
        have thirdData := nodeClock_removeRootPost_data secondStorage secondData.1 thirdRoot
          rootPre secondData.2 (by simpa only [thirdIndexEq] using thirdEvent)
          (by simpa only [thirdIndexEq] using thirdPresent) (by simpa only [thirdIndexEq] using thirdHead)
        have same := sourceRemoveNodeRangeLoop_finished (by omega) thirdTail
        subst after
        have finalEq : (index + 2) - 2 = index := by omega
        simpa only [finalEq] using thirdData

end LNF.Reducible.DfsD3
