module

import LNF.Reducible.SourceCallerRootRegistrationData
public import LNF.Reducible.SourceNodeClockAddData

public section

/-! Exact clock payloads during root registration before caller graph creation.
Only ordinary graph-independent core ownership and BEFORE contents are inputs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerTreeAddNode_clockPayloadFrame {before after : OwnedHeap} {tree children intervals reverse cell : Nat} {node : Int}
    (storage : BackendStorageCore before tree children intervals reverse)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) : StoredRegionFrame before after (fun role => role.isTree = false) := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap root appendRoot rootChildren parents allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have childRun : OwnedArrayStoreRun before (.reference children) node cell (.childList node) [] ⟨childHeap, allocated.owners⟩ := .store allocate childAssign
    have first := nodeTree_clockFrame_store storage.live (childRegistry_dictionaryOwned storage.children)
      rfl childRun
    have childStorage := backendCore_childStore storage childRun
    have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) childStorage.fields (by decide) parentField
    have second := nodeTree_clockFrame_write parentOwner rfl parentAssign
    obtain ⟨entries, order, typed⟩ := dictionaryWrite_beforeType parentAssign
    have parentStorage := backendCore_otherDictionary childStorage typed parentOwner
      (by simp) (by intro key; simp) (by simp)
      (by simpa [dictionaryWrite,typed] using parentAssign.symm)
    obtain ⟨dictionary, values, keys, reference, dictionaryTyped, dictionaryOwner⟩ := parentStorage.children.dictionary
    have same : children = dictionary := Value.reference.inj reference
    subst dictionary
    cases appendRoot <;> simp [readSubscript] at rootList
    rename_i rootKey
    have actual : readSubscript parentHeap (.reference children) (.integer rootKey) = some rootChildren := by
      simpa [readSubscript, dictionaryTyped] using rootList
    obtain ⟨address, array, cellReference, owned, cellTyped⟩ := parentStorage.children.cells rootKey rootChildren actual
    rw [cellReference] at append
    have third := nodeTree_clockFrame_append owned rfl append
    exact storedRegionFrame_trans first (storedRegionFrame_trans second third)


theorem sourceCallerVirtualTreeAddEdge_clockPayloadFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse : Nat} {root node : Int}
    (storage : BackendStorageCore before tree children intervals reverse)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree root node root after) : StoredRegionFrame before ⟨after, before.owners⟩ (fun role => role.isTree = false) := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    obtain ⟨address, reference, owned⟩ := storage.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    exact nodeTree_clockFrame_append owned rfl append
  | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)




theorem sourceCallerAddNodeDfs_clockData {before after : OwnedHeap} {tree children intervals reverse childCell intervalCell : Nat}
    {node root low ending : Int} {data : Int → Option (List Value)} {order : List Int}
    {reverseData : Int → Option Value} {reverseOrder : List Int}
    (storage : BackendStorageCore before tree children intervals reverse)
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
  obtain ⟨originalClock⟩ := storage.clock
  have intervalOwned : before.owners intervals = some .intervalDictionary := by
    have same : intervals = originalClock.intervalAddress := Value.reference.inj originalClock.intervalReference
    simpa [same] using originalClock.intervalOwned
  have reverseOwned : before.owners reverse = some .reverseDictionary := by
    have same : reverse = originalClock.reverseAddress := Value.reference.inj originalClock.reverseReference
    simpa [same] using originalClock.reverseOwned
  have different : intervals ≠ reverse := storage_roles_separate before.owners intervals reverse _ _ intervalOwned reverseOwned (by decide)
  obtain ⟨attributes,attributeOrder,treeTyped⟩ := storage.fields.attributes
  cases run with
  | @add nodeAdded intervalled edgeHeap firstReverse secondReverse slotted afterHeap edgeRoot intervalRoot augmentedRoot rhsRoot lhsRoot time oldEnd finalStamp initialCell augmentedCell finalCell treeNode edgeArgument edge intervalRootRead initialLookup initialEnd interval first second augmentedRootRead augmentedLookup augmentedEnd slot rhsRootRead lhsRootRead finalLookup finalEnd last =>
    have nodeStorage := (sourceCallerTreeAddNode_coreFrame storage treeNode).1
    have f1 := sourceCallerTreeAddNode_clockPayloadFrame storage treeNode
    have f2 := sourceCallerVirtualTreeAddEdge_clockPayloadFrame nodeStorage edge
    have nodeTree : nodeAdded.heap tree = before.heap tree := by
      cases treeNode with
      | add allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
        have allocatedTree := (allocateOwned_existingObjects allocate _ _ treeTyped).trans treeTyped
        have firstTree := sourceCallerDictionaryWrite_attributes allocatedTree childAssign
        have secondTree := sourceCallerDictionaryWrite_attributes (firstTree.trans allocatedTree) parentAssign
        exact (arrayMutation_attributes _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _
          (secondTree.trans (firstTree.trans allocatedTree))).trans
            (secondTree.trans (firstTree.trans (allocateOwned_existingObjects allocate _ _ treeTyped)))
    have edgeFrame := sourceCallerVirtualTreeAddEdge_nonrootFrame nodeStorage edge
    have edgeTree : edgeHeap tree = before.heap tree :=
      (edgeFrame tree .treeAttributes nodeStorage.fields.owned (by simp [StorageRole.isTree])).1.trans nodeTree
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
    have intervalStorage := backendCore_intervalStore (sourceCallerVirtualTreeAddEdge_core nodeStorage edge) interval
    have firstStorage := (sourceCallerReverseWrite_coreFrame intervalStorage first).1
    have secondStorage := (sourceCallerReverseWrite_coreFrame firstStorage second).1
    have edgeCore := sourceCallerVirtualTreeAddEdge_core nodeStorage edge
    obtain ⟨edgeClock⟩ := edgeCore.clock
    have edgeIntervalOwned : nodeAdded.owners intervals = some .intervalDictionary := by
      have same : intervals = edgeClock.intervalAddress := Value.reference.inj edgeClock.intervalReference
      simpa [same] using edgeClock.intervalOwned
    have intervalTree := nodeClock_intervalStore_treeFrame edgeCore.live edgeIntervalOwned interval
    have firstTree := sourceCallerReverseWrite_treeFrame intervalStorage first
    have secondTree := sourceCallerReverseWrite_treeFrame firstStorage second
    have augmentedTree : secondReverse tree = before.heap tree :=
      (secondTree tree .treeAttributes firstStorage.fields.owned rfl).1.trans
        ((firstTree tree .treeAttributes intervalStorage.fields.owned rfl).1.trans
          ((intervalTree tree .treeAttributes edgeCore.fields.owned rfl).1.trans edgeTree))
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
    obtain ⟨clock⟩ := secondStorage.clock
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
