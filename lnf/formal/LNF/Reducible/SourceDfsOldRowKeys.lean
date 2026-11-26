module

import LNF.Reducible.SourceDfsRegisteredRowKeys
public import LNF.Reducible.SourceTreeNodeClockPayloadFrames
import LNF.Reducible.SourceDfsAddNodeRun
import LNF.Reducible.SourceDfsConstructorTypes

public section

/-! Complete registration preserves every OTHER child/interval key lookup,
    including absent keys. Together with the existing fresh-key theorem this
    yields exact dictionary key transitions, without AFTER-state certificates.
    Full legal caller key coverage remains a separate composition. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem childDictionaryTyped {state : OwnedHeap} {children : Nat}
    (registry : ChildCellRegistry state (.reference children)) :
    ∃ entries order, state.heap children = some (.dictionary entries order) := by
  obtain ⟨address, entries, order, reference, typed, owned⟩ := registry.dictionary
  exact ⟨entries, order, by simpa only [Value.reference.inj reference] using typed⟩

private theorem reverseWrite_intervalFrame {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {key : Int} {value : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : dictionaryWrite before.heap (.reference reverse) key value = some after) :
    after intervals = before.heap intervals := by
  obtain ⟨clock⟩ := storage.core.clock
  have intervalOwned : before.owners intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  have reverseOwned : before.owners reverse = some .reverseDictionary := by
    simpa only [Value.reference.inj clock.reverseReference] using clock.reverseOwned
  exact dictionaryWrite_other_owner_frame reverseOwned intervalOwned (by decide) run


private theorem dictionaryWrite_oldKey {heap after : Heap} {address : Nat}
    {key other : Int} {value : Value} (different : other ≠ key)
    (run : dictionaryWrite heap (.reference address) key value = some after) :
    readSubscript after (.reference address) (.integer other) =
      readSubscript heap (.reference address) (.integer other) := by
  obtain ⟨entries, order, typed⟩ := dictionaryWrite_beforeType run
  have next := dictionaryWrite_dictionary heap after address entries order key value typed run
  simp [readSubscript, next, typed, different]

private theorem ownedArrayStore_oldKey {before after : OwnedHeap} {dictionary address : Nat}
    {key other : Int} {role : StorageRole} {values : List Value}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (different : other ≠ key)
    (run : OwnedArrayStoreRun before (.reference dictionary) key address role values after) :
    readSubscript after.heap (.reference dictionary) (.integer other) =
      readSubscript before.heap (.reference dictionary) (.integer other) := by
  cases run with
  | store allocate assign =>
    obtain ⟨entries, order, read⟩ := typed
    have frame := allocateOwned_existingObjects allocate dictionary _ read
    simpa only [readSubscript, frame] using dictionaryWrite_oldKey different assign

theorem sourceTreeAddNode_oldRowKey {before after : OwnedHeap}
    {tree children intervals reverse graph cell : Nat} {node key : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (different : key ≠ node)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    readSubscript after.heap (.reference children) (.integer key) =
      readSubscript before.heap (.reference children) (.integer key) := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap root appendRoot rootChildren parents allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have stored : OwnedArrayStoreRun before (.reference children) node cell (.childList node) []
        ⟨childHeap, allocated.owners⟩ := .store allocate childAssign
    have next := maintainedStorage_childStore storage stored
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) next.core.fields (by decide) parentField
    have childOwned := childRegistry_dictionaryOwned next.core.children
    have parentFrame := dictionaryWrite_other_owner_frame parentOwned childOwned (by decide) parentAssign
    obtain ⟨entries, order, typed⟩ := childDictionaryTyped next.core.children
    have arrayFrame := arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append)
      children entries order (parentFrame.trans typed)
    have frame : afterHeap children = childHeap children := arrayFrame.trans parentFrame
    simpa only [readSubscript, frame] using
      ownedArrayStore_oldKey (childDictionaryTyped storage.core.children) different stored

theorem sourceAddNodeDfs_oldRowKeys {before after : OwnedHeap}
    {tree children intervals reverse graph childCell intervalCell : Nat} {node key : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (different : key ≠ node)
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    readSubscript after.heap (.reference children) (.integer key) =
      readSubscript before.heap (.reference children) (.integer key) ∧
    readSubscript after.heap (.reference intervals) (.integer key) =
      readSubscript before.heap (.reference intervals) (.integer key) := by
  cases run with
  | @add nodeAdded intervalled edgeHeap firstReverse secondReverse slotted afterHeap edgeRoot intervalRoot augmentedRoot rhsRoot lhsRoot time oldEnd finalStamp initialCell augmentedCell finalCell treeNode edgeArgument edge intervalRootRead initialLookup initialEnd interval first second augmentedRootRead augmentedLookup augmentedEnd slot rhsRootRead lhsRootRead finalLookup finalEnd last =>
    have nodeRead := sourceTreeAddNode_oldRowKey storage different treeNode
    have nodeStorage := sourceTreeAddNode_maintained storage treeNode
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage edge
    have edgeFrame := (nodeClock_virtualAdd_nonrootFrame nodeStorage edge) children .childDictionary
      (childRegistry_dictionaryOwned nodeStorage.core.children) (by decide)
    obtain ⟨clock⟩ := edgeStorage.core.clock
    have intervalOwned : nodeAdded.owners intervals = some .intervalDictionary := by
      simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
    have intervalTree := nodeClock_intervalStore_treeFrame edgeStorage.core.live intervalOwned interval
    have intervalChildFrame := (intervalTree children .childDictionary
      (childRegistry_dictionaryOwned edgeStorage.core.children) rfl).1
    have intervalStorage := maintainedStorage_intervalStore edgeStorage interval
    have firstStorage := maintainedHistory_projection intervalStorage (sourceReverseWrite_history intervalStorage first)
    have secondStorage := maintainedHistory_projection firstStorage (sourceReverseWrite_history firstStorage second)
    have slotStorage := maintainedStorage_array secondStorage (arraySet_mutation slot)
    have firstChildFrame := (nodeClock_reverseWrite_treeFrame intervalStorage first children .childDictionary
      (childRegistry_dictionaryOwned intervalStorage.core.children) rfl).1
    have secondChildFrame := (nodeClock_reverseWrite_treeFrame firstStorage second children .childDictionary
      (childRegistry_dictionaryOwned firstStorage.core.children) rfl).1
    obtain ⟨entries, order, typed⟩ := childDictionaryTyped secondStorage.core.children
    have slotChildFrame := arrayMutation_dictionary _ _ (arraySet_mutation slot) children entries order typed
    have lastChildFrame := (nodeClock_reverseWrite_treeFrame slotStorage last children .childDictionary
      (childRegistry_dictionaryOwned slotStorage.core.children) rfl).1
    have childFrame : afterHeap children = nodeAdded.heap children :=
      lastChildFrame.trans (slotChildFrame.trans (secondChildFrame.trans
        (firstChildFrame.trans (intervalChildFrame.trans edgeFrame.1))))
    have firstIntervalFrame := reverseWrite_intervalFrame intervalStorage first
    have secondIntervalFrame := reverseWrite_intervalFrame firstStorage second
    obtain ⟨secondClock⟩ := secondStorage.core.clock
    have intervalTyped : secondReverse intervals = some (.dictionary secondClock.intervalEntries secondClock.intervalOrder) := by
      simpa only [Value.reference.inj secondClock.intervalReference] using secondClock.intervalHeap
    have slotIntervalFrame := arrayMutation_dictionary _ _ (arraySet_mutation slot)
      intervals secondClock.intervalEntries secondClock.intervalOrder intervalTyped
    have lastIntervalFrame := reverseWrite_intervalFrame slotStorage last
    have intervalFrame : afterHeap intervals = intervalled.heap intervals :=
      lastIntervalFrame.trans (slotIntervalFrame.trans (secondIntervalFrame.trans firstIntervalFrame))
    obtain ⟨beforeClock⟩ := storage.core.clock
    have beforeIntervalOwned : before.owners intervals = some .intervalDictionary := by
      simpa only [Value.reference.inj beforeClock.intervalReference] using beforeClock.intervalOwned
    have nodeIntervalFrame := (sourceTreeAddNode_clockPayloadFrame storage treeNode)
      intervals .intervalDictionary beforeIntervalOwned rfl
    have edgeIntervalFrame := (sourceVirtualTreeAddEdge_clockPayloadFrame nodeStorage edge)
      intervals .intervalDictionary (nodeIntervalFrame.2.trans beforeIntervalOwned) rfl
    have edgeIntervalTyped : ∃ entries order, edgeHeap intervals = some (.dictionary entries order) :=
      ⟨clock.intervalEntries, clock.intervalOrder, by
        simpa only [Value.reference.inj clock.intervalReference] using clock.intervalHeap⟩
    have prefixIntervalFrame : edgeHeap intervals = before.heap intervals :=
      edgeIntervalFrame.1.trans nodeIntervalFrame.1
    have storedOld := ownedArrayStore_oldKey edgeIntervalTyped different interval
    constructor
    · simpa only [readSubscript, childFrame] using nodeRead
    · simpa only [readSubscript, intervalFrame, prefixIntervalFrame] using storedOld

end LNF.Reducible.DfsD3
