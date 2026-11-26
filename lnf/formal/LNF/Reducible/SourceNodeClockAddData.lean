module

public import LNF.Reducible.SourceTreeNodeClockPayloadFrames

public section

/-! Actual complete add_node_dfs clock contents. All repeated current reads,
    allocation/store, chained reverse writes and root-end +=2 retain source
    order. Ordinary BEFORE clock data supplies operands; no after clock input. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem nodeClock_freshStore_data {before after : OwnedHeap} {intervals cell : Nat} {node : Int} {values : List Value}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists before.heap intervals data order) (absent : data node = none)
    (run : OwnedArrayStoreRun before (.reference intervals) node cell (.intervalList node) values after) :
    SnapshotDictionaryLists after.heap intervals (snapshotListDataSet data node values) (order ++ [node]) := by
  cases run with
  | store allocate assign =>
    have allocatedView := snapshotDictionaryLists_existingFrame view (allocateOwned_existingObjects allocate)
    have stored := snapshotDictionaryLists_store allocatedView (allocateOwned_new_role allocate).2 assign
    have absentEntry := (allocatedView.absent node).mpr absent
    simp only [SnapshotDictionaryLists.entries] at absentEntry stored
    simpa only [absentEntry,ite_true] using stored

theorem nodeClock_store_otherDictionary {before after : OwnedHeap} {intervals cell reverse : Nat} {node : Int} {values : List Value}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap reverse = some (.dictionary entries order)) (different : reverse ≠ intervals)
    (run : OwnedArrayStoreRun before (.reference intervals) node cell (.intervalList node) values after) : after.heap reverse = before.heap reverse := by
  cases run with
  | store allocate assign =>
    exact (dictionaryWrite_addressFrame assign different).trans (allocateOwned_existingObjects allocate _ _ typed)

theorem sourceAddNodeDfs_clockData {before after : OwnedHeap} {tree children intervals reverse graph childCell intervalCell : Nat}
    {node root low ending : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (view : SnapshotDictionaryLists before.heap intervals data order) (absent : data node = none)
    (rootData : data root = some [.integer low,.integer ending])
    (reverseTyped : before.heap reverse = some (.dictionary reverseData reverseOrder))
    (reverseEnd : reverseData ending = some (.integer root))
    (reverseNext : reverseData (ending + 1) = none) (reverseLast : reverseData (ending + 2) = none)
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    SnapshotDictionaryLists after.heap intervals
      (snapshotListDataSet (snapshotListDataSet data node [.integer ending,.integer (ending + 1)]) root [.integer low,.integer (ending + 2)]) (order ++ [node]) ∧
    after.heap reverse = some (.dictionary
      (fun key => if key = ending + 2 then some (.integer root) else if key = ending + 1 then some (.integer node) else if key = ending then some (.integer node) else reverseData key)
      ((reverseOrder ++ [ending + 1]) ++ [ending + 2])) := by
  have differentNode : node ≠ root := by intro equal; rw [equal,rootData] at absent; cases absent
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
  | @add nodeAdded intervalled edgeHeap firstReverse secondReverse slotted afterHeap edgeRoot intervalRoot augmentedRoot rhsRoot lhsRoot time oldEnd finalStamp initialCell augmentedCell finalCell treeNode edgeArgument edge intervalRootRead initialLookup initialEnd interval first second augmentedRootRead augmentedLookup augmentedEnd slot rhsRootRead lhsRootRead finalLookup finalEnd last =>
    have nodeHistory := sourceTreeAddNode_history storage treeNode
    have nodeStorage := sourceTreeAddNode_maintained storage treeNode
    have f1 := sourceTreeAddNode_clockPayloadFrame storage treeNode
    have f2 := sourceVirtualTreeAddEdge_clockPayloadFrame nodeStorage edge
    have treePrefix := maintainedBackendHistory_trans nodeHistory (sourceTreeAddEdge_history nodeStorage edge)
    have edgeTree : edgeHeap tree = before.heap tree := maintainedHistory_attributeFrame treeTyped treePrefix
    have prefixFrame := storedRegionFrame_trans f1 f2
    have edgeView := nodeClock_intervalData_frame originalClock view prefixFrame
    have edgeReverse : edgeHeap reverse = some (.dictionary reverseData reverseOrder) :=
      (prefixFrame reverse .reverseDictionary reverseOwned rfl).1.trans reverseTyped
    have rootEqual : intervalRoot = root := Value.integer.inj (Option.some.inj (intervalRootRead.symm.trans
      (by simpa only [readAttribute,edgeTree] using rootRead)))
    subst intervalRoot
    obtain ⟨rootCell,rootCellRead,rootCellTyped⟩ := snapshotDictionaryLists_dataRead edgeView rootData
    have initialEqual : initialCell = .reference rootCell := Option.some.inj (initialLookup.symm.trans rootCellRead)
    rw [initialEqual] at initialEnd
    have rootTyped : edgeHeap rootCell = some (.array [.integer low,.integer ending]) := rootCellTyped
    have timeEqual : time = ending := by simpa [readSubscript,rootTyped] using initialEnd.symm
    subst time
    have stored := nodeClock_freshStore_data edgeView absent interval
    have intervalReverse := nodeClock_store_otherDictionary edgeReverse (Ne.symm different) interval
    have firstData := dictionaryWrite_dictionary intervalled.heap firstReverse reverse reverseData reverseOrder ending (.integer node)
      (intervalReverse.trans edgeReverse) first
    simp only [reverseEnd,Option.some_ne_none,ite_false] at firstData
    have secondData := dictionaryWrite_dictionary firstReverse secondReverse reverse
      (fun key => if key = ending then some (.integer node) else reverseData key) reverseOrder (ending + 1) (.integer node) firstData second
    have differentNext : ending + 1 ≠ ending := by omega
    have differentLast : ending + 2 ≠ ending := by omega
    have nextLast : ending + 2 ≠ ending + 1 := by omega
    simp only [differentNext,ite_false,reverseNext,ite_true] at secondData
    have firstView := snapshotDictionaryLists_otherWrite stored different first
    have secondView := snapshotDictionaryLists_otherWrite firstView different second
    have intervalStorage := maintainedStorage_intervalStore (sourceTreeAddEdge_maintained nodeStorage edge) interval
    have secondStorage := maintainedHistory_projection (maintainedHistory_projection intervalStorage (sourceReverseWrite_history intervalStorage first))
      (sourceReverseWrite_history (maintainedHistory_projection intervalStorage (sourceReverseWrite_history intervalStorage first)) second)
    have augmentedTree : secondReverse tree = before.heap tree := maintainedHistory_attributeFrame treeTyped
      (maintainedBackendHistory_trans treePrefix (.intervalStore interval
        (maintainedBackendHistory_trans (sourceReverseWrite_history intervalStorage first)
          (sourceReverseWrite_history (maintainedHistory_projection intervalStorage (sourceReverseWrite_history intervalStorage first)) second))))
    have augmentedEqual : augmentedRoot = root := Value.integer.inj (Option.some.inj (augmentedRootRead.symm.trans
      (by simpa only [readAttribute,augmentedTree] using rootRead)))
    subst augmentedRoot
    have storedRoot : snapshotListDataSet data node [.integer ending,.integer (ending + 1)] root = some [.integer low,.integer ending] := by
      simpa [snapshotListDataSet,Ne.symm differentNode] using rootData
    obtain ⟨currentRootCell,currentRootRead,currentRootTyped⟩ := snapshotDictionaryLists_dataRead secondView storedRoot
    have augmentedCellEqual : augmentedCell = .reference currentRootCell := Option.some.inj (augmentedLookup.symm.trans currentRootRead)
    rw [augmentedCellEqual] at augmentedEnd slot
    have oldEndEqual : oldEnd = ending := by simpa [readSubscript,currentRootTyped] using augmentedEnd.symm
    subst oldEnd
    obtain ⟨clock⟩ := secondStorage.core.clock
    have slotView := nodeClock_slotData clock secondView storedRoot currentRootRead slot
    have updatedRoot : snapshotListDataSet (snapshotListDataSet data node [.integer ending,.integer (ending + 1)]) root
        ([.integer low,.integer ending].set 1 (.integer (ending + 2))) root = some [.integer low,.integer (ending + 2)] := by
      simp [snapshotListDataSet]
    have slotTree : slotted tree = before.heap tree :=
      (arrayMutation_attributes _ _ (arraySet_mutation slot) _ _ _ (augmentedTree.trans treeTyped)).trans augmentedTree
    have rhsEqual : rhsRoot = root := Value.integer.inj (Option.some.inj (rhsRootRead.symm.trans
      (by simpa only [readAttribute,slotTree] using rootRead)))
    subst rhsRoot
    have lhsEqual : lhsRoot = root := Value.integer.inj (Option.some.inj (lhsRootRead.symm.trans
      (by simpa only [readAttribute,slotTree] using rootRead)))
    subst lhsRoot
    obtain ⟨finalRootCell,finalRootRead,finalRootTyped⟩ := snapshotDictionaryLists_dataRead slotView updatedRoot
    have finalCellEqual : finalCell = .reference finalRootCell := Option.some.inj (finalLookup.symm.trans finalRootRead)
    rw [finalCellEqual] at finalEnd
    have finalEqual : finalStamp = ending + 2 := by simpa [readSubscript,finalRootTyped] using finalEnd.symm
    subst finalStamp
    have finalView := snapshotDictionaryLists_otherWrite slotView different last
    have slotReverse := arrayMutation_dictionary _ _ (arraySet_mutation slot) _ _ _ secondData
    have finalReverse := dictionaryWrite_dictionary slotted afterHeap reverse
      (fun key => if key = ending + 1 then some (.integer node) else if key = ending then some (.integer node) else reverseData key)
      (reverseOrder ++ [ending + 1]) (ending + 2) (.integer root) (slotReverse.trans secondData) last
    simp only [nextLast,differentLast,ite_false,reverseLast,ite_true] at finalReverse
    exact ⟨by simpa using finalView,finalReverse⟩

end LNF.Reducible.DfsD3
