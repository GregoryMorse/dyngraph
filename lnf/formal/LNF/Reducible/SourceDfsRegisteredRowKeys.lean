module

public import LNF.Reducible.SourceNodeClockTreeFrames
import LNF.Reducible.SourceDfsAddNodeRun
import LNF.Reducible.SourceDfsConstructorTypes

public section

/-! Exact fresh row references survive complete literal registration calls.
    Uses native receiver provenance, dictionary typing and source frames;
    no desired AFTER key domain. Legal caller history/key coverage is separate. -/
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

theorem sourceTreeAddNode_rowKey {before after : OwnedHeap}
    {tree children intervals reverse graph cell : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    readSubscript after.heap (.reference children) (.integer node) = some (.reference cell) := by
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
    simpa only [readSubscript, frame] using dictionaryWrite_read childAssign

theorem sourceAddNodeDfs_rowKeys {before after : OwnedHeap}
    {tree children intervals reverse graph childCell intervalCell : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    readSubscript after.heap (.reference children) (.integer node) = some (.reference childCell) ∧
    readSubscript after.heap (.reference intervals) (.integer node) = some (.reference intervalCell) := by
  cases run with
  | @add nodeAdded intervalled edgeHeap firstReverse secondReverse slotted afterHeap edgeRoot intervalRoot augmentedRoot rhsRoot lhsRoot time oldEnd finalStamp initialCell augmentedCell finalCell treeNode edgeArgument edge intervalRootRead initialLookup initialEnd interval first second augmentedRootRead augmentedLookup augmentedEnd slot rhsRootRead lhsRootRead finalLookup finalEnd last =>
    have nodeRead := sourceTreeAddNode_rowKey storage treeNode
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
    constructor
    · simpa only [readSubscript, childFrame] using nodeRead
    · simpa only [readSubscript, intervalFrame] using ownedArrayStore_pointer interval

end LNF.Reducible.DfsD3
