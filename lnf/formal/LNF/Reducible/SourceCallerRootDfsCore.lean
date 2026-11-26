module

public import LNF.Reducible.SourceLnfStateCallerBinding

public section

/-! init_dfs_with_root precedes the caller's graph allocations. Derive the
    actual graph-independent core and caller payload frames directly from
    Tree/node/clock operations; no dummy graph or after certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerTreeAddNode_coreFrame {before after : OwnedHeap} {tree children intervals reverse cell : Nat} {node : Int}
    (core : BackendStorageCore before tree children intervals reverse)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    BackendStorageCore after tree children intervals reverse ∧ SnapshotPayloadFrame before after := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap root appendRoot rootChildren parents allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have childRun : OwnedArrayStoreRun before (.reference children) node cell (.childList node) [] ⟨childHeap,allocated.owners⟩ := .store allocate childAssign
    have f1 := snapshotOwnedArrayStore_frame core.live (childRegistry_dictionaryOwned core.children) (by simp [SnapshotPayloadRegion]) childRun
    have childCore := backendCore_childStore core childRun
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) childCore.fields (by decide) parentField
    obtain ⟨entries,order,parentTyped⟩ := dictionaryWrite_beforeType parentAssign
    have f2 := snapshotDictionaryWrite_frame parentOwned (by simp [SnapshotPayloadRegion]) parentAssign
    have parentCore := backendCore_otherDictionary childCore parentTyped parentOwned (by simp) (by intro key; simp) (by simp)
      (by simpa [dictionaryWrite,parentTyped] using parentAssign.symm)
    have f3 : SnapshotPayloadFrame ⟨parentHeap,allocated.owners⟩ ⟨afterHeap,allocated.owners⟩ := by
      cases appendRoot <;> simp [readSubscript] at rootList
      rename_i rootNode
      obtain ⟨address,values,reference,owned,typed⟩ := parentCore.children.cells rootNode rootChildren rootList
      rw [reference] at append
      exact snapshotArrayAppend_frame owned (by simp [SnapshotPayloadRegion]) append
    exact ⟨backendCore_array (before := ⟨parentHeap,allocated.owners⟩) parentCore (arrayAppend_mutation _ _ _ _ append),
      snapshotPayloadFrame_trans f1 (snapshotPayloadFrame_trans f2 f3)⟩

theorem sourceCallerReverseWrite_coreFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse : Nat}
    {key : Int} {value : Value} (core : BackendStorageCore before tree children intervals reverse)
    (run : dictionaryWrite before.heap (.reference reverse) key value = some after) :
    BackendStorageCore ⟨after,before.owners⟩ tree children intervals reverse ∧ SnapshotPayloadFrame before ⟨after,before.owners⟩ := by
  obtain ⟨clock⟩ := core.clock
  have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
  have owned : before.owners reverse = some .reverseDictionary := by simpa [same] using clock.reverseOwned
  obtain ⟨entries,order,typed⟩ := dictionaryWrite_beforeType run
  exact ⟨backendCore_otherDictionary core typed owned (by simp) (by intro node; simp) (by simp)
      (by simpa [dictionaryWrite,typed] using run.symm),
    snapshotDictionaryWrite_frame owned (by simp [SnapshotPayloadRegion]) run⟩

theorem sourceCallerAddNodeDfs_coreFrame {before after : OwnedHeap} {tree children intervals reverse childCell intervalCell : Nat} {node : Int}
    (core : BackendStorageCore before tree children intervals reverse)
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    BackendStorageCore after tree children intervals reverse ∧ SnapshotPayloadFrame before after := by
  cases run with
  | @add nodeAdded intervalled edgeHeap firstReverse secondReverse slotted afterHeap edgeRoot intervalRoot augmentedRoot rhsRoot lhsRoot time oldEnd finalStamp initialCell augmentedCell finalCell treeNode edgeArgument edge intervalRootRead initialLookup initialEnd interval first second augmentedRootRead augmentedLookup augmentedEnd slot rhsRootRead lhsRootRead finalLookup finalEnd last =>
    have nodeResult := sourceCallerTreeAddNode_coreFrame core treeNode
    have edgeResult : BackendStorageCore ⟨edgeHeap,nodeAdded.owners⟩ tree children intervals reverse ∧ SnapshotPayloadFrame nodeAdded ⟨edgeHeap,nodeAdded.owners⟩ := by
      cases edge with
      | virtualReturn header virtual rootRead append =>
        obtain ⟨address,reference,owned⟩ := nodeResult.1.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
        rw [reference] at append
        exact ⟨backendCore_array nodeResult.1 (arrayAppend_mutation _ _ _ _ append),
          snapshotArrayAppend_frame owned (by simp [SnapshotPayloadRegion]) append⟩
      | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)
    obtain ⟨clock⟩ := edgeResult.1.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have intervalOwned : (⟨edgeHeap,nodeAdded.owners⟩ : OwnedHeap).owners intervals = some .intervalDictionary := by simpa [same] using clock.intervalOwned
    have f3 := snapshotOwnedArrayStore_frame edgeResult.1.live intervalOwned (by simp [SnapshotPayloadRegion]) interval
    have intervalCore := backendCore_intervalStore edgeResult.1 interval
    have firstResult := sourceCallerReverseWrite_coreFrame intervalCore first
    have secondResult := sourceCallerReverseWrite_coreFrame (before := ⟨firstReverse,intervalled.owners⟩) firstResult.1 second
    obtain ⟨currentClock⟩ := secondResult.1.clock
    obtain ⟨slotAddress,reference,owned⟩ := currentClock.cellsOwned augmentedRoot augmentedCell augmentedLookup
    rw [reference] at slot
    have f6 := snapshotArraySet_frame owned (by simp [SnapshotPayloadRegion]) slot
    have slotCore := backendCore_array (before := ⟨secondReverse,intervalled.owners⟩) secondResult.1 (arraySet_mutation slot)
    have lastResult := sourceCallerReverseWrite_coreFrame (before := ⟨slotted,intervalled.owners⟩) slotCore last
    exact ⟨lastResult.1,snapshotPayloadFrame_trans nodeResult.2 (snapshotPayloadFrame_trans edgeResult.2
      (snapshotPayloadFrame_trans f3 (snapshotPayloadFrame_trans firstResult.2 (snapshotPayloadFrame_trans secondResult.2
        (snapshotPayloadFrame_trans f6 lastResult.2)))))⟩

end LNF.Reducible.DfsD3
