module

public import LNF.Reducible.SourceRedSeqStateConstructor
import LNF.Reducible.SourceDfsInitRowKeyDomain
import LNF.Reducible.SourceDfsOldRowKeys

public section

/-! Actual caller constructor row domains. Root registration precedes graph
allocation, so derive its key transitions from the existing graph-independent
core. No dummy graph, supplied domain or desired AFTER certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem childDictionaryTyped {state : OwnedHeap} {children : Nat}
    (registry : ChildCellRegistry state (.reference children)) :
    ∃ entries order, state.heap children = some (.dictionary entries order) := by
  obtain ⟨address, entries, order, reference, typed, owned⟩ := registry.dictionary
  exact ⟨entries, order, by simpa only [Value.reference.inj reference] using typed⟩

private theorem reverseWrite_intervalFrame {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse : Nat} {key : Int} {value : Value}
    (storage : BackendStorageCore before tree children intervals reverse)
    (run : dictionaryWrite before.heap (.reference reverse) key value = some after) :
    after intervals = before.heap intervals := by
  obtain ⟨clock⟩ := storage.clock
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

private theorem reverseWrite_treeFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse : Nat}
    {key : Int} {value : Value} (storage : BackendStorageCore before tree children intervals reverse)
    (run : dictionaryWrite before.heap (.reference reverse) key value = some after) : OwnedTreeFrame before ⟨after,before.owners⟩ := by
  obtain ⟨clock⟩ := storage.clock
  have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
  have owned : before.owners reverse = some .reverseDictionary := by simpa [same] using clock.reverseOwned
  exact ownedTreeFrame_ofHeapFrame (dictionaryWrite_foreign_frame owned rfl run)

private theorem virtualEdge_nonrootFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse : Nat} {root node : Int}
    (storage : BackendStorageCore before tree children intervals reverse)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree root node root after) :
    StoredRegionFrame before ⟨after,before.owners⟩ (fun role => role.isTree = true ∧ role ≠ .rootChildren) := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    obtain ⟨address,reference,owned⟩ := storage.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    have actual := append
    cases typed : before.heap address <;> simp [arrayAppend,typed] at append
    rename_i object
    cases object <;> try simp at append
    exact storedRegionFrame_ofRole (arrayAppend_roleFrame typed owned actual) (fun _ member => member.2)
  | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)

private theorem treeNode_clockFrame {before after : OwnedHeap} {tree children intervals reverse cell : Nat} {node : Int}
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
    have parentStorage := backendCore_otherDictionary childStorage typed parentOwner (by simp) (by intro key; simp) (by simp)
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


private theorem virtualEdge_clockFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse : Nat} {root node : Int}
    (storage : BackendStorageCore before tree children intervals reverse)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree root node root after) : StoredRegionFrame before ⟨after, before.owners⟩ (fun role => role.isTree = false) := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    obtain ⟨address, reference, owned⟩ := storage.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    exact nodeTree_clockFrame_append owned rfl append
  | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)



private theorem virtualEdge_coreFrame {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse : Nat} {root node : Int}
    (core : BackendStorageCore before tree children intervals reverse)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree root node root after) :
    BackendStorageCore ⟨after,before.owners⟩ tree children intervals reverse ∧ SnapshotPayloadFrame before ⟨after,before.owners⟩ := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    obtain ⟨address,reference,owned⟩ := core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    exact ⟨backendCore_array core (arrayAppend_mutation _ _ _ _ append),
      snapshotArrayAppend_frame owned (by simp [SnapshotPayloadRegion]) append⟩
  | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)

private theorem treeAddNode_rowKey {before after : OwnedHeap}
    {tree children intervals reverse cell : Nat} {node : Int}
    (storage : BackendStorageCore before tree children intervals reverse)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    readSubscript after.heap (.reference children) (.integer node) = some (.reference cell) := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap root appendRoot rootChildren parents allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have stored : OwnedArrayStoreRun before (.reference children) node cell (.childList node) []
        ⟨childHeap, allocated.owners⟩ := .store allocate childAssign
    have next := backendCore_childStore storage stored
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) next.fields (by decide) parentField
    have childOwned := childRegistry_dictionaryOwned next.children
    have parentFrame := dictionaryWrite_other_owner_frame parentOwned childOwned (by decide) parentAssign
    obtain ⟨entries, order, typed⟩ := childDictionaryTyped next.children
    have arrayFrame := arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append)
      children entries order (parentFrame.trans typed)
    have frame : afterHeap children = childHeap children := arrayFrame.trans parentFrame
    simpa only [readSubscript, frame] using dictionaryWrite_read childAssign

private theorem addNode_rowKeys {before after : OwnedHeap}
    {tree children intervals reverse childCell intervalCell : Nat} {node : Int}
    (storage : BackendStorageCore before tree children intervals reverse)
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    readSubscript after.heap (.reference children) (.integer node) = some (.reference childCell) ∧
    readSubscript after.heap (.reference intervals) (.integer node) = some (.reference intervalCell) := by
  cases run with
  | @add nodeAdded intervalled edgeHeap firstReverse secondReverse slotted afterHeap edgeRoot intervalRoot augmentedRoot rhsRoot lhsRoot time oldEnd finalStamp initialCell augmentedCell finalCell treeNode edgeArgument edge intervalRootRead initialLookup initialEnd interval first second augmentedRootRead augmentedLookup augmentedEnd slot rhsRootRead lhsRootRead finalLookup finalEnd last =>
    have nodeRead := treeAddNode_rowKey storage treeNode
    have nodeStorage := (sourceCallerTreeAddNode_coreFrame storage treeNode).1
    have edgeStorage := (virtualEdge_coreFrame nodeStorage edge).1
    have edgeFrame := (virtualEdge_nonrootFrame nodeStorage edge) children .childDictionary
      (childRegistry_dictionaryOwned nodeStorage.children) (by decide)
    obtain ⟨clock⟩ := edgeStorage.clock
    have intervalOwned : nodeAdded.owners intervals = some .intervalDictionary := by
      simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
    have intervalTree := nodeClock_intervalStore_treeFrame edgeStorage.live intervalOwned interval
    have intervalChildFrame := (intervalTree children .childDictionary
      (childRegistry_dictionaryOwned edgeStorage.children) rfl).1
    have intervalStorage := backendCore_intervalStore edgeStorage interval
    have firstStorage := (sourceCallerReverseWrite_coreFrame intervalStorage first).1
    have secondStorage := (sourceCallerReverseWrite_coreFrame firstStorage second).1
    have slotStorage := backendCore_array secondStorage (arraySet_mutation slot)
    have firstChildFrame := (reverseWrite_treeFrame intervalStorage first children .childDictionary
      (childRegistry_dictionaryOwned intervalStorage.children) rfl).1
    have secondChildFrame := (reverseWrite_treeFrame firstStorage second children .childDictionary
      (childRegistry_dictionaryOwned firstStorage.children) rfl).1
    obtain ⟨entries, order, typed⟩ := childDictionaryTyped secondStorage.children
    have slotChildFrame := arrayMutation_dictionary _ _ (arraySet_mutation slot) children entries order typed
    have lastChildFrame := (reverseWrite_treeFrame slotStorage last children .childDictionary
      (childRegistry_dictionaryOwned slotStorage.children) rfl).1
    have childFrame : afterHeap children = nodeAdded.heap children :=
      lastChildFrame.trans (slotChildFrame.trans (secondChildFrame.trans
        (firstChildFrame.trans (intervalChildFrame.trans edgeFrame.1))))
    have firstIntervalFrame := reverseWrite_intervalFrame intervalStorage first
    have secondIntervalFrame := reverseWrite_intervalFrame firstStorage second
    obtain ⟨secondClock⟩ := secondStorage.clock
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

private theorem treeAddNode_oldRowKey {before after : OwnedHeap}
    {tree children intervals reverse cell : Nat} {node key : Int}
    (storage : BackendStorageCore before tree children intervals reverse)
    (different : key ≠ node)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    readSubscript after.heap (.reference children) (.integer key) =
      readSubscript before.heap (.reference children) (.integer key) := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap root appendRoot rootChildren parents allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have stored : OwnedArrayStoreRun before (.reference children) node cell (.childList node) []
        ⟨childHeap, allocated.owners⟩ := .store allocate childAssign
    have next := backendCore_childStore storage stored
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) next.fields (by decide) parentField
    have childOwned := childRegistry_dictionaryOwned next.children
    have parentFrame := dictionaryWrite_other_owner_frame parentOwned childOwned (by decide) parentAssign
    obtain ⟨entries, order, typed⟩ := childDictionaryTyped next.children
    have arrayFrame := arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append)
      children entries order (parentFrame.trans typed)
    have frame : afterHeap children = childHeap children := arrayFrame.trans parentFrame
    simpa only [readSubscript, frame] using
      ownedArrayStore_oldKey (childDictionaryTyped storage.children) different stored

private theorem addNode_oldRowKeys {before after : OwnedHeap}
    {tree children intervals reverse childCell intervalCell : Nat} {node key : Int}
    (storage : BackendStorageCore before tree children intervals reverse)
    (different : key ≠ node)
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    readSubscript after.heap (.reference children) (.integer key) =
      readSubscript before.heap (.reference children) (.integer key) ∧
    readSubscript after.heap (.reference intervals) (.integer key) =
      readSubscript before.heap (.reference intervals) (.integer key) := by
  cases run with
  | @add nodeAdded intervalled edgeHeap firstReverse secondReverse slotted afterHeap edgeRoot intervalRoot augmentedRoot rhsRoot lhsRoot time oldEnd finalStamp initialCell augmentedCell finalCell treeNode edgeArgument edge intervalRootRead initialLookup initialEnd interval first second augmentedRootRead augmentedLookup augmentedEnd slot rhsRootRead lhsRootRead finalLookup finalEnd last =>
    have nodeRead := treeAddNode_oldRowKey storage different treeNode
    have nodeStorage := (sourceCallerTreeAddNode_coreFrame storage treeNode).1
    have edgeStorage := (virtualEdge_coreFrame nodeStorage edge).1
    have edgeFrame := (virtualEdge_nonrootFrame nodeStorage edge) children .childDictionary
      (childRegistry_dictionaryOwned nodeStorage.children) (by decide)
    obtain ⟨clock⟩ := edgeStorage.clock
    have intervalOwned : nodeAdded.owners intervals = some .intervalDictionary := by
      simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
    have intervalTree := nodeClock_intervalStore_treeFrame edgeStorage.live intervalOwned interval
    have intervalChildFrame := (intervalTree children .childDictionary
      (childRegistry_dictionaryOwned edgeStorage.children) rfl).1
    have intervalStorage := backendCore_intervalStore edgeStorage interval
    have firstStorage := (sourceCallerReverseWrite_coreFrame intervalStorage first).1
    have secondStorage := (sourceCallerReverseWrite_coreFrame firstStorage second).1
    have slotStorage := backendCore_array secondStorage (arraySet_mutation slot)
    have firstChildFrame := (reverseWrite_treeFrame intervalStorage first children .childDictionary
      (childRegistry_dictionaryOwned intervalStorage.children) rfl).1
    have secondChildFrame := (reverseWrite_treeFrame firstStorage second children .childDictionary
      (childRegistry_dictionaryOwned firstStorage.children) rfl).1
    obtain ⟨entries, order, typed⟩ := childDictionaryTyped secondStorage.children
    have slotChildFrame := arrayMutation_dictionary _ _ (arraySet_mutation slot) children entries order typed
    have lastChildFrame := (reverseWrite_treeFrame slotStorage last children .childDictionary
      (childRegistry_dictionaryOwned slotStorage.children) rfl).1
    have childFrame : afterHeap children = nodeAdded.heap children :=
      lastChildFrame.trans (slotChildFrame.trans (secondChildFrame.trans
        (firstChildFrame.trans (intervalChildFrame.trans edgeFrame.1))))
    have firstIntervalFrame := reverseWrite_intervalFrame intervalStorage first
    have secondIntervalFrame := reverseWrite_intervalFrame firstStorage second
    obtain ⟨secondClock⟩ := secondStorage.clock
    have intervalTyped : secondReverse intervals = some (.dictionary secondClock.intervalEntries secondClock.intervalOrder) := by
      simpa only [Value.reference.inj secondClock.intervalReference] using secondClock.intervalHeap
    have slotIntervalFrame := arrayMutation_dictionary _ _ (arraySet_mutation slot)
      intervals secondClock.intervalEntries secondClock.intervalOrder intervalTyped
    have lastIntervalFrame := reverseWrite_intervalFrame slotStorage last
    have intervalFrame : afterHeap intervals = intervalled.heap intervals :=
      lastIntervalFrame.trans (slotIntervalFrame.trans (secondIntervalFrame.trans firstIntervalFrame))
    obtain ⟨beforeClock⟩ := storage.clock
    have beforeIntervalOwned : before.owners intervals = some .intervalDictionary := by
      simpa only [Value.reference.inj beforeClock.intervalReference] using beforeClock.intervalOwned
    have nodeIntervalFrame := (treeNode_clockFrame storage treeNode)
      intervals .intervalDictionary beforeIntervalOwned rfl
    have edgeIntervalFrame := (virtualEdge_clockFrame nodeStorage edge)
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

theorem sourceCallerAddNodeDfs_rowKeyDomain {before after : OwnedHeap}
    {tree children intervals reverse childCell intervalCell : Nat} {node : Int}
    (core : BackendStorageCore before tree children intervals reverse)
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference children) (.integer key) ≠ none ↔
        key = node ∨ readSubscript before.heap (.reference children) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference intervals) (.integer key) ≠ none ↔
        key = node ∨ readSubscript before.heap (.reference intervals) (.integer key) ≠ none) := by
  intro key
  by_cases same : key = node
  · subst key
    obtain ⟨child,interval⟩ := addNode_rowKeys core run
    simp [child,interval]
  · obtain ⟨child,interval⟩ := addNode_oldRowKeys core same run
    simp only [child,interval,same,false_or,iff_self,and_self]

theorem sourceCallerInitDfsRoot_rowKeyDomain {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat} {root : Int}
    (live : StorageLive before)
    (run : SourceCallerInitDfsRootRun layout cell intervals reverse tuple root before after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔ key = 0 ∨ key = root) ∧
      (readSubscript after.heap (.reference intervals) (.integer key) ≠ none ↔ key = 0 ∨ key = root) := by
  cases run with
  | @root initialized after childCell intervalCell init operands addRoot =>
    have core := (sourceCallerInitDfsTupleRun_result live init).1
    have added := sourceCallerAddNodeDfs_rowKeyDomain core addRoot
    cases init with
    | @initializeRun constructed tupleAfter seed returnTuple =>
      have domain := sourceInitDfs_rowKeyDomain seed
      have original := sourceInitDfs_core live seed
      obtain ⟨address,entries,order,reference,typed,owned⟩ := original.children.dictionary
      have childTyped : _ := typed
      have same := Value.reference.inj reference
      subst address
      have childFrame := allocateOwned_existingObjects returnTuple _ _ childTyped
      obtain ⟨clock⟩ := original.clock
      have intervalTyped : constructed.heap intervals = some (.dictionary clock.intervalEntries clock.intervalOrder) := by
        simpa only [Value.reference.inj clock.intervalReference] using clock.intervalHeap
      have intervalFrame := allocateOwned_existingObjects returnTuple _ _ intervalTyped
      intro key
      have childDomain : readSubscript initialized.heap (.reference layout.successors) (.integer key) ≠ none ↔ key = 0 := by
        simpa only [readSubscript,childFrame] using (domain key).1
      have intervalDomain : readSubscript initialized.heap (.reference intervals) (.integer key) ≠ none ↔ key = 0 := by
        simpa only [readSubscript,intervalFrame] using (domain key).2
      simpa only [childDomain,intervalDomain,or_comm] using added key

private theorem rootGraph_existingFrame {before after : OwnedHeap} {root : Int} {dictionary cell : Nat}
    (run : SourceCallerRootGraphRun root dictionary cell before after) : ExistingObjectFrame before.heap after.heap := by
  cases run with
  | construct set dictionary =>
    exact existingObjects_trans (allocateOwned_existingObjects set) (allocateOwned_existingObjects dictionary)

theorem sourceRedSeqStateRun_keyCoverage {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {root : Int}
    (live : StorageLive before) (run : SourceRedSeqStateRun layout root before after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  have memory := sourceRedSeqStateRun_memory live run
  cases run with
  | initializeRun dfs lnf successors predecessors returnTuple =>
    have core := (sourceCallerInitDfsRootRun_result live dfs).1
    have domain := sourceCallerInitDfsRoot_rowKeyDomain live dfs
    have privateMemory := sourceLnfInitRootRun_privateMemory core.live lnf
    have frame := existingObjects_trans privateMemory.objects
      (existingObjects_trans (rootGraph_existingFrame successors)
        (existingObjects_trans (rootGraph_existingFrame predecessors) (allocateOwned_existingObjects returnTuple)))
    obtain ⟨address,entries,order,reference,typed,owned⟩ := core.children.dictionary
    have same := Value.reference.inj reference
    subst address
    have childFrame := frame _ _ typed
    obtain ⟨clock⟩ := core.clock
    have intervalFrame := frame _ _ clock.intervalHeap
    intro key
    have childDomain : readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔ key = 0 ∨ key = root := by
      simpa only [readSubscript,childFrame] using (domain key).1
    have intervalDomain : readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔ key = 0 ∨ key = root := by
      simpa only [readSubscript,Value.reference.inj clock.intervalReference,intervalFrame] using (domain key).2
    have succDomain : readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔ key = root := by
      by_cases same : key = root <;> simp [readSubscript,memory.successors.dictionaryTyped,sourceCallerRootGraphEntries,same]
    have predDomain : readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none ↔ key = root := by
      by_cases same : key = root <;> simp [readSubscript,memory.predecessors.dictionaryTyped,sourceCallerRootGraphEntries,same]
    rw [childDomain,intervalDomain,succDomain,predDomain]
    exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

end LNF.Reducible.DfsD3
