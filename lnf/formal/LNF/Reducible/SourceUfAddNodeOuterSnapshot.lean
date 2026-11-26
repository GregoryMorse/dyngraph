module

public import LNF.Reducible.SourceUfAddNodeMemory
public import LNF.Reducible.SourceUfOuterSavedMemory
import LNF.Reducible.SourceUfInsertionValues

public section

/-! Saved native tuple/link/copy contents through the actual complete add_node.
    Source-derived frames, ordinary BEFORE typing/owners; no AFTER oracle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfMakeSetRun_payloadFrame {before after : OwnedHeap} {lp forest : Nat} {node : Int}
    (live : StorageLive before) (forestRead : sourceOfflineDsuForest before.heap lp = some forest)
    (forestOwned : before.owners forest = some (.privateStorage 72))
    (run : SourceUfMakeSetRun lp node before after) : SnapshotPayloadFrame before after := by
  intro address role owned member
  cases role <;> simp only [SnapshotPayloadRegion] at member
  rename_i token
  have different : token ≠ 72 := by
    intro same
    subst token
    simp at member
  exact sourceUfMakeSetRun_privateExceptForest live forestRead forestOwned run address token different owned

theorem sourceUfAddNode_payloadFrame {before after : OwnedHeap}
    {self successors predecessors tree children intervals reverse parents types lp forest : Nat}
    {node : Int} {parentRole typeRole selfRole : StorageRole}
    {fields : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before tree children intervals reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners parents = some parentRole)
    (typeOwned : before.owners types = some typeRole)
    (selfOwned : before.owners self = some selfRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole)
    (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion selfRole)
    (lpTyped : before.heap lp = some (.attributes fields order))
    (forestRead : sourceOfflineDsuForest before.heap lp = some forest)
    (forestOwned : before.owners forest = some (.privateStorage 72))
    (run : SourceUfAddNodeRun self successors predecessors tree children intervals reverse parents types lp node before after) :
    SnapshotPayloadFrame before after := by
  cases run with
  | add succRead succ predRead pred treeRead intervalRead reverseRead dfs loops lpRead makeSet work =>
    have s1 := maintainedStorage_graphStore storage succ
    have p1 := sourceGraphCellStore_otherRegistry storage.core.live predRegistry succ
    have s2 := sourceUfGraphStore_otherMaintained s1 p1 pred
    have m1 := sourceUfGraphCellStore_snapshotFrame storage.core.live storage.graph.owned succ
    have m2 := snapshotPayloadFrame_trans m1 (sourceUfGraphCellStore_snapshotFrame s1.core.live p1.owned pred)
    have m3 := snapshotPayloadFrame_trans m2 (sourceAddNodeDfs_snapshotFrame s2 dfs)
    have h3 := sourceAddNodeDfs_history s2 dfs
    have s3 := maintainedHistory_projection s2 h3
    have o1 := (sourceGraphCellStore_liveOwners storage.core.live succ).2
    have o2 := (sourceGraphCellStore_liveOwners s1.core.live pred).2
    have o3 : ∀ address role, before.owners address = some role → _ :=
      fun address role owned => maintainedHistory_oldOwners s2 h3 address role (o2 address role (o1 address role owned))
    have m4 := snapshotPayloadFrame_trans m3 (sourceUfLoopRegistration_payloadFrame (o3 _ _ parentOwned) (o3 _ _ typeOwned)
      parentExcluded typeExcluded loops)
    have lp1 := graphCellStore_attributeFrame lpTyped succ
    have lp2 := graphCellStore_attributeFrame (lp1.trans lpTyped) pred
    have lp3 := maintainedHistory_anyAttributeFrame (lp2.trans (lp1.trans lpTyped)) h3
    have lpBefore := lp3.trans (lp2.trans lp1)
    cases loops with
    | @assign parentHeap typeHeap parentRead parentWrite typeRead typeWrite =>
      have live4 := dictionaryWrite_storageLive (dictionaryWrite_storageLive s3.core.live parentWrite) typeWrite
      have lp4 := dictionaryMutation_attributeObjectFrame (lpBefore.trans lpTyped) (dictionaryWrite_dictionaryMutation parentWrite)
      have lp5 := dictionaryMutation_attributeObjectFrame (lp4.trans (lpBefore.trans lpTyped)) (dictionaryWrite_dictionaryMutation typeWrite)
      have lpFrame := lp5.trans (lp4.trans lpBefore)
      have currentForest : sourceOfflineDsuForest typeHeap lp = some forest := by
        simpa only [sourceOfflineDsuForest,readAttribute,lpFrame] using forestRead
      have m5 := sourceUfMakeSetRun_payloadFrame live4 currentForest (o3 _ _ forestOwned) makeSet
      cases work with
      | increment read write =>
        exact snapshotPayloadFrame_trans m4 (snapshotPayloadFrame_trans m5
          (sourceUfAttributeAssign_payloadFrame
            (sourceUfMakeSetRun_oldOwners live4 makeSet _ _ (o3 _ _ selfOwned)) selfExcluded write))

theorem sourceUfGraphCellStore_arrayFrame {before after : OwnedHeap} {address dictionary cell : Nat}
    {node : Int} {stored values : List Value}
    (typed : before.heap address = some (.array values))
    (run : SourceGraphCellStoreRun dictionary node cell stored before after) :
    after.heap address = before.heap address := by
  cases run with
  | store allocate assign =>
    have first := allocateOwned_existingObjects allocate _ _ typed
    exact (dictionaryWrite_array_frame (first.trans typed) assign).trans first

theorem sourceUfAddNode_privateArrayFrame {before after : OwnedHeap}
    {self successors predecessors tree children intervals reverse parents types lp forest : Nat}
    {node : Int} {parentRole typeRole selfRole : StorageRole}
    {address token : Nat} {values : List Value}
    {fields : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before tree children intervals reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners parents = some parentRole)
    (typeOwned : before.owners types = some typeRole)
    (selfOwned : before.owners self = some selfRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole)
    (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion selfRole)
    (lpTyped : before.heap lp = some (.attributes fields order))
    (forestRead : sourceOfflineDsuForest before.heap lp = some forest)
    (forestOwned : before.owners forest = some (.privateStorage 72))
    (array : before.heap address = some (.array values))
    (arrayOwned : before.owners address = some (.privateStorage token))
    (notForest : token ≠ 72)
    (run : SourceUfAddNodeRun self successors predecessors tree children intervals reverse parents types lp node before after) :
    after.heap address = before.heap address := by
  cases run with
  | add succRead succ predRead pred treeRead intervalRead reverseRead dfs loops lpRead makeSet work =>
    have s1 := maintainedStorage_graphStore storage succ
    have p1 := sourceGraphCellStore_otherRegistry storage.core.live predRegistry succ
    have s2 := sourceUfGraphStore_otherMaintained s1 p1 pred
    have a1 := sourceUfGraphCellStore_arrayFrame array succ
    have a2 := sourceUfGraphCellStore_arrayFrame (a1.trans array) pred
    have a3 := (sourceAddNodeDfs_privateFrame s2 dfs) _ _ ((sourceGraphCellStore_liveOwners s1.core.live pred).2 _ _
      ((sourceGraphCellStore_liveOwners storage.core.live succ).2 _ _ arrayOwned))
    have array3 := a3.1.trans (a2.trans (a1.trans array))
    have h3 := sourceAddNodeDfs_history s2 dfs
    have s3 := maintainedHistory_projection s2 h3
    have o1 := (sourceGraphCellStore_liveOwners storage.core.live succ).2
    have o2 := (sourceGraphCellStore_liveOwners s1.core.live pred).2
    have o3 : ∀ address role, before.owners address = some role → _ :=
      fun address role owned => maintainedHistory_oldOwners s2 h3 address role (o2 address role (o1 address role owned))
    have lp1 := graphCellStore_attributeFrame lpTyped succ
    have lp2 := graphCellStore_attributeFrame (lp1.trans lpTyped) pred
    have lp3 := maintainedHistory_anyAttributeFrame (lp2.trans (lp1.trans lpTyped)) h3
    have lpBefore := lp3.trans (lp2.trans lp1)
    cases loops with
    | @assign parentHeap typeHeap parentRead parentWrite typeRead typeWrite =>
      have live4 := dictionaryWrite_storageLive (dictionaryWrite_storageLive s3.core.live parentWrite) typeWrite
      have lp4 := dictionaryMutation_attributeObjectFrame (lpBefore.trans lpTyped) (dictionaryWrite_dictionaryMutation parentWrite)
      have lp5 := dictionaryMutation_attributeObjectFrame (lp4.trans (lpBefore.trans lpTyped)) (dictionaryWrite_dictionaryMutation typeWrite)
      have lpFrame := lp5.trans (lp4.trans lpBefore)
      have currentForest : sourceOfflineDsuForest typeHeap lp = some forest := by
        simpa only [sourceOfflineDsuForest,readAttribute,lpFrame] using forestRead
      have array4 := (dictionaryWrite_array_frame array3 parentWrite).trans array3
      have array5 := (dictionaryWrite_array_frame array4 typeWrite).trans array4
      have madeFrame := sourceUfMakeSetRun_privateExceptForest live4 currentForest (o3 _ _ forestOwned)
        makeSet address token notForest (o3 _ _ arrayOwned)
      cases work with
      | increment read write =>
        exact (ufAttributeAssign_arrayFrame (madeFrame.1.trans array5) write).trans
          (madeFrame.1.trans ((dictionaryWrite_array_frame array4 typeWrite).trans
            ((dictionaryWrite_array_frame array3 parentWrite).trans (a3.1.trans (a2.trans a1)))))

theorem sourceUfAddNode_outerSnapshotFrame {before after : OwnedHeap}
    {self successors predecessors tree children intervals reverse parents types lp forest : Nat}
    {node : Int} {parentRole typeRole selfRole : StorageRole}
    {saved : UfInsertionSaved} {targets : UfInsertionTargets} {data : UfInsertionPayload} {links : List UfSavedLink}
    {fields : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before tree children intervals reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners parents = some parentRole)
    (typeOwned : before.owners types = some typeRole)
    (selfOwned : before.owners self = some selfRole)
    (parentExcluded : ¬ SnapshotPayloadRegion parentRole)
    (typeExcluded : ¬ SnapshotPayloadRegion typeRole)
    (selfExcluded : ¬ SnapshotPayloadRegion selfRole)
    (lpTyped : before.heap lp = some (.attributes fields order))
    (forestRead : sourceOfflineDsuForest before.heap lp = some forest)
    (forestOwned : before.owners forest = some (.privateStorage 72))
    (memory : UfInsertionSavedMemory before saved)
    (outerMemory : UfInsertionOuterSavedMemory before saved links)
    (contents : UfInsertionPayloadContents before.heap saved data)
    (dfsTupleOwned : before.owners saved.dfsTuple = some (.privateStorage 32))
    (tuple : before.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)))
    (linkList : before.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))))
    (linkRows : UfSavedLinksContents before.heap links)
    (run : SourceUfAddNodeRun self successors predecessors tree children intervals reverse parents types lp node before after) :
    UfInsertionPayloadContents after.heap saved data ∧
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have frame := sourceUfAddNode_payloadFrame storage predRegistry parentOwned typeOwned selfOwned
    parentExcluded typeExcluded selfExcluded lpTyped forestRead forestOwned run
  have nativeContents : UfInsertionPayloadContents after.heap saved data :=
    ⟨snapshotContents_payloadFrame memory.dfs contents.dfs frame,
      (frame _ _ dfsTupleOwned (by simp [SnapshotPayloadRegion])).1.trans contents.dfsTuple,
      (frame _ _ memory.childRowsOwned (by simp [SnapshotPayloadRegion])).1.trans contents.children,
      (frame _ _ memory.intervalRowsOwned (by simp [SnapshotPayloadRegion])).1.trans contents.intervals,
      (frame _ _ outerMemory.forest (by simp [SnapshotPayloadRegion])).1.trans contents.forest,
      (frame _ _ outerMemory.parents (by simp [SnapshotPayloadRegion])).1.trans contents.parents,
      (frame _ _ outerMemory.types (by simp [SnapshotPayloadRegion])).1.trans contents.types,
      (frame _ _ outerMemory.counts (by simp [SnapshotPayloadRegion])).1.trans contents.counts⟩
  have arrays : ∀ address token values, before.heap address = some (.array values) →
      before.owners address = some (.privateStorage token) → token ≠ 72 →
      after.heap address = before.heap address := by
    intro address token values typed owned different
    exact sourceUfAddNode_privateArrayFrame storage predRegistry parentOwned typeOwned selfOwned
      parentExcluded typeExcluded selfExcluded lpTyped forestRead forestOwned typed owned different run
  exact ⟨nativeContents,(arrays _ 92 _ tuple outerMemory.tuple (by decide)).trans tuple,
    (arrays _ 90 _ linkList outerMemory.linksOwned (by decide)).trans linkList,
    fun link member => (arrays _ 91 _ (linkRows link member) (outerMemory.rows link member) (by decide)).trans (linkRows link member)⟩

end LNF.Reducible.DfsD3
