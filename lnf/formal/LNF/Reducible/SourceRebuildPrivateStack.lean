module

public import LNF.Reducible.SourceRebuildVirtualParent

public section

/-! Actual tree mutations protect the private stack by existing role provenance.
    Compose this protection with parent assignment, pushes and next while head. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceTreeAddNode_privateStack {before after : OwnedHeap}
    {tree children intervals reverse graph cell stack : Nat} {node : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners stack = some (.privateStorage 2))
    (typed : before.heap stack = some (.array values))
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    after.owners stack = some (.privateStorage 2) ∧ after.heap stack = some (.array values) := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap root appendRoot rootChildren parents
      allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain
      rootList append checkFalse =>
    have allocatedFrame := allocateOwned_old_frame storage.core.live owned allocate
    have allocatedTyped := allocatedFrame.1.trans typed
    have childTyped := (dictionaryWrite_array_frame allocatedTyped childAssign).trans allocatedTyped
    have parentTyped := (dictionaryWrite_array_frame childTyped parentAssign).trans childTyped
    have childStorage := maintainedStorage_childStore storage (.store allocate childAssign)
    have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary)
      childStorage.core.fields (by decide) parentField
    obtain ⟨entries,order,parentDictionary⟩ := dictionaryWrite_beforeType parentAssign
    have parentStorage := maintainedStorage_otherWrite childStorage parentDictionary parentOwner
      MaintainedAuxiliaryRole.parent parentAssign
    cases appendRoot <;> simp [readSubscript] at rootList
    rename_i key
    obtain ⟨rootCell,rootValues,rootReference,rootOwned,rootTyped⟩ :=
      parentStorage.core.children.cells key rootChildren rootList
    subst rootChildren
    have appendFrame := arrayAppend_roleFrame rootTyped rootOwned append
    have stackOwned := allocatedFrame.2.trans owned
    exact ⟨stackOwned,(appendFrame stack (.privateStorage 2) stackOwned (by simp)).trans parentTyped⟩

theorem sourceTreeAddEdge_virtualPrivateStack {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph stack : Nat} {source target root : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners stack = some (.privateStorage 2))
    (typed : before.heap stack = some (.array values))
    (virtualRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer source))
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) :
    after stack = some (.array values) := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    obtain ⟨rootCell,rootReference,rootOwned⟩ :=
      storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    subst_vars
    obtain ⟨object,rootTyped⟩ := storage.core.live rootCell .rootChildren rootOwned
    cases object <;> simp [arrayAppend,rootTyped] at append
    rename_i rootValues
    have different := storage_roles_separate before.owners stack rootCell
      (.privateStorage 2) .rootChildren owned rootOwned (by simp)
    rw [← append]
    exact (replaceObject_other _ _ _ _ different).trans typed
  | realReturn different body depthFalse checkFalse =>
    have rootSame : root = source := by
      cases body with
      | virtualAppend header => exact Value.integer.inj (Option.some.inj (header.rootRead.symm.trans virtualRead))
      | real header => exact Value.integer.inj (Option.some.inj (header.rootRead.symm.trans virtualRead))
    exact False.elim (different rootSame.symm)

theorem sourceRebuildDescend_virtualParentAndStack {before after : OwnedHeap}
    {tree children intervals reverse graph stack parents : Nat} {parent child : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners stack = some (.privateStorage 2))
    (empty : before.heap stack = some (.array []))
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer parent))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    readSubscript after.heap (.reference parents) (.integer child) = some (.integer parent) ∧
      ∃ parentTuple childTuple,
        after.heap parentTuple = some (.array [.integer parent,pre]) ∧
        after.heap childTuple = some (.array [.integer child,.none]) ∧
        after.heap stack = some (.array [.reference parentTuple,.reference childTuple]) := by
  obtain ⟨entries,order,parentTyped,parentWritten,parentLookup⟩ :=
    sourceRebuildDescend_virtualParentWrites rootRead parentRead run
  cases run with
  | descend treeNode treeEdge parentPush childPush =>
    obtain ⟨nodeOwned,nodeEmpty⟩ := sourceTreeAddNode_privateStack storage owned empty treeNode
    have nodeStorage := sourceTreeAddNode_maintained storage treeNode
    have nodeRoot := (sourceTreeAddNode_parentWrites rootRead parentRead treeNode).1
    have edgeEmpty := sourceTreeAddEdge_virtualPrivateStack nodeStorage nodeOwned nodeEmpty nodeRoot treeEdge
    obtain ⟨parentTuple,childTuple,parentSeparate,childSeparate,parentRead,childRead,stackRead⟩ :=
      sourceRebuildParentChildPush_contents edgeEmpty parentPush childPush
    exact ⟨parentLookup,parentTuple,childTuple,parentRead,childRead,stackRead⟩

theorem sourceRebuildDescend_virtualChildWhile {before pushed after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited parents : Nat}
    {order : Option Nat} {parent child time finalTime : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners stack = some (.privateStorage 2))
    (empty : before.heap stack = some (.array []))
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer parent))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (descend : SourceRebuildDescendRun tree children stack parent child pre before pushed)
    (loop : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order
      time pushed finalTime after) :
    readSubscript pushed.heap (.reference parents) (.integer child) = some (.integer parent) ∧
      ∃ (popped : Heap) (prepared iterated : OwnedHeap) (cursor : Value)
        (parentTuple : Nat) (nextTime : Int),
        popped parentTuple = some (.array [.integer parent,pre]) ∧
        popped stack = some (.array [.reference parentTuple]) ∧
        SourceRebuildPrepareRun intervals reverse graph allsources visited order child time .none
          ⟨popped,pushed.owners⟩ cursor (time + 1) prepared ∧
        SourceRebuildScanRun tree children intervals reverse graph stack visited order child (time + 1)
          cursor 0 prepared nextTime iterated ∧
        SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order
          nextTime iterated finalTime after := by
  have parentLookup := (sourceRebuildDescend_virtualParentAndStack storage owned empty rootRead parentRead descend).1
  cases descend with
  | descend treeNode treeEdge parentPush childPush =>
    obtain ⟨nodeOwned,nodeEmpty⟩ := sourceTreeAddNode_privateStack storage owned empty treeNode
    have nodeStorage := sourceTreeAddNode_maintained storage treeNode
    have nodeRoot := (sourceTreeAddNode_parentWrites rootRead parentRead treeNode).1
    have edgeEmpty := sourceTreeAddEdge_virtualPrivateStack nodeStorage nodeOwned nodeEmpty nodeRoot treeEdge
    exact ⟨parentLookup,sourceRebuildParentChildPush_whileChild edgeEmpty parentPush childPush loop⟩

end LNF.Reducible.DfsD3
