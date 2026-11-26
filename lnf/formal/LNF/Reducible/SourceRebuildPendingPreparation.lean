module

public import LNF.Reducible.SourceRebuildPendingStack

public section

/-! Existing pending tuple protection through actual preparation and scan. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem allocation_oldOwner {before after : OwnedHeap}
    {address location : Nat} {role oldRole : StorageRole} {object oldObject : Object}
    (typed : before.heap location = some oldObject)
    (owned : before.owners location = some oldRole)
    (run : allocateOwned before address role object = some after) :
    after.owners location = some oldRole := by
  have different : location ≠ address := by
    intro same
    have fresh := allocateOwned_fresh run
    rw [← same,typed] at fresh
    cases fresh
  obtain ⟨heap,owners⟩ := allocateOwned_result run
  simpa [owners,different] using owned

private theorem enterCursorFrame {before after : OwnedHeap}
    {intervals reverse visited stack : Nat} {node time : Int} {values : List Value}
    (owned : before.owners stack = some (.privateStorage 11))
    (typed : before.heap stack = some (.array values))
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    after.owners stack = some (.privateStorage 11) ∧ after.heap stack = some (.array values) := by
  have finalTyped := sourceRebuildEnterClock_arrayContents typed run
  cases run with
  | @enter visitedHeap afterHeap intervalled cell visit interval reverseWrite =>
    obtain ⟨previous,current,visitedTyped,currentTyped,membership⟩ := rebuildVisitedInsert_membership visit
    have different : stack ≠ visited := by
      intro same
      rw [same,visitedTyped] at typed
      cases typed
    have visitedStack := (visitedInsert_otherSetFrame different visit).trans typed
    cases interval with
    | @store allocated assigned allocate assign =>
      have allocatedOwner := allocation_oldOwner (before := ⟨visitedHeap,before.owners⟩)
        (after := allocated) visitedStack owned allocate
      exact ⟨allocatedOwner,finalTyped⟩

private theorem preCursorFrame {before after : OwnedHeap}
    {graph allsources stack : Nat} {order : Option Nat} {node : Int} {pre : Value} {values : List Value}
    (owned : before.owners stack = some (.privateStorage 11))
    (typed : before.heap stack = some (.array values))
    (run : SourceRebuildPreRun graph allsources order node before pre after) :
    after.owners stack = some (.privateStorage 11) ∧ after.heap stack = some (.array values) := by
  cases run with
  | native mode source allocate =>
    exact ⟨allocation_oldOwner typed owned allocate,
      (allocateOwned_existingObjects allocate _ _ typed).trans typed⟩
  | sorted mode source keys enumeration allocate =>
    exact ⟨allocation_oldOwner typed owned allocate,
      (allocateOwned_existingObjects allocate _ _ typed).trans typed⟩

private theorem prepareCursorFrame {before after : OwnedHeap}
    {intervals reverse graph allsources visited stack : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre cursor : Value} {values : List Value}
    (owned : before.owners stack = some (.privateStorage 11))
    (typed : before.heap stack = some (.array values))
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before cursor nextTime after) :
    after.owners stack = some (.privateStorage 11) ∧ after.heap stack = some (.array values) := by
  cases run with
  | fresh pending clock iterator =>
    obtain ⟨enteredOwner,enteredTyped⟩ := enterCursorFrame owned typed clock
    exact preCursorFrame enteredOwner enteredTyped iterator
  | resume => exact ⟨owned,typed⟩

theorem sourceRebuildPendingCursor_prepare {before after : OwnedHeap}
    {intervals reverse graph allsources visited : Nat} {node time nextTime : Int} {pre cursor : Value}
    (valid : SourceRebuildPendingCursor before pre)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
      before cursor nextTime after) :
    ∃ address receiver index, cursor = .reference address ∧
      after.owners address = some (.privateStorage 11) ∧
      after.heap address = some (.array [receiver,.integer index]) := by
  cases run with
  | fresh pending clock iterator =>
    obtain ⟨address,receiver,equal,owned,typed,fresh⟩ := sourceRebuildPre_nativeCursorOwned iterator
    exact ⟨address,receiver,0,equal,owned,typed⟩
  | resume initialized =>
    rcases valid with none | cursor
    · exact False.elim (initialized none)
    · exact cursor

theorem sourceRebuildPendingStack_prepare {before after : OwnedHeap}
    {intervals reverse graph allsources visited stack : Nat} {node time nextTime : Int}
    {pre cursor : Value} {rows : List RebuildPendingRow}
    (pending : SourceRebuildPendingStack before stack rows)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
      before cursor nextTime after) : SourceRebuildPendingStack after stack rows := by
  obtain ⟨stackOwner,stackTyped⟩ := sourceRebuildPrepare_privateStack pending.owned pending.contents run
  refine ⟨stackOwner,stackTyped,?_,?_⟩
  · intro row member
    obtain ⟨owned,typed⟩ := pending.tuples row member
    exact sourceRebuildPrepare_existingTupleFrame owned typed run
  · intro row member
    rcases pending.cursors row member with none | ⟨address,receiver,index,equal,owned,typed⟩
    · exact Or.inl none
    · obtain ⟨afterOwner,afterTyped⟩ := prepareCursorFrame owned typed run
      exact Or.inr ⟨address,receiver,index,equal,afterOwner,afterTyped⟩

theorem sourceTreeAddNode_pendingStack {before after : OwnedHeap}
    {tree children intervals reverse graph stack cell : Nat} {node : Int} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    SourceRebuildPendingStack after stack rows := by
  obtain ⟨stackOwner,stackTyped⟩ := sourceTreeAddNode_privateStack storage pending.owned pending.contents run
  refine ⟨stackOwner,stackTyped,?_,?_⟩
  · intro row member
    obtain ⟨owned,typed⟩ := pending.tuples row member
    exact sourceTreeAddNode_existingTupleFrame storage owned typed run
  · intro row member
    rcases pending.cursors row member with none | ⟨address,receiver,index,equal,owned,typed⟩
    · exact Or.inl none
    · obtain ⟨afterOwner,afterTyped⟩ := sourceTreeAddNode_privateCursor storage owned typed run
      exact Or.inr ⟨address,receiver,index,equal,afterOwner,afterTyped⟩

theorem sourceTreeAddEdge_pendingStack {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph stack : Nat} {parent child root : Int}
    {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDefaultTreeAddEdgeRun before.heap tree parent child root after) :
    SourceRebuildPendingStack ⟨after,before.owners⟩ stack rows := by
  have stackTyped := sourceTreeAddEdge_privateStack storage pending.owned pending.contents childField run
  refine ⟨pending.owned,stackTyped,?_,?_⟩
  · intro row member
    obtain ⟨owned,typed⟩ := pending.tuples row member
    exact ⟨owned,sourceTreeAddEdge_existingTupleFrame storage owned typed childField run⟩
  · intro row member
    rcases pending.cursors row member with none | ⟨address,receiver,index,equal,owned,typed⟩
    · exact Or.inl none
    · have afterTyped := sourceTreeAddEdge_privateCursor storage owned typed childField run
      exact Or.inr ⟨address,receiver,index,equal,owned,afterTyped⟩

theorem sourceRebuildPendingStack_descend {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {parent child : Int} {pre : Value}
    {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (cursor : SourceRebuildPendingCursor before pre)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    ∃ parentTuple childTuple, SourceRebuildPendingStack after stack
      (rows ++ [(parentTuple,parent,pre),(childTuple,child,.none)]) := by
  cases run with
  | @descend nodeAdded parentPushed finalState edgeHeap childCell root treeNode treeEdge parentPush childPush =>
    have nodePending := sourceTreeAddNode_pendingStack storage pending treeNode
    have nodeHistory := sourceTreeAddNode_history storage treeNode
    have nodeStorage := maintainedHistory_projection storage nodeHistory
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped nodeHistory
    have nodeField : readAttribute nodeAdded.heap (.reference tree) "succ" = some (.reference children) := by
      simpa only [readAttribute,frame] using childField
    have edgePending := sourceTreeAddEdge_pendingStack nodeStorage nodePending nodeField treeEdge
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage treeEdge
    have edgeCursor : SourceRebuildPendingCursor ⟨edgeHeap,nodeAdded.owners⟩ pre := by
      rcases cursor with none | ⟨address,receiver,index,equal,owned,typed⟩
      · exact Or.inl none
      · obtain ⟨nodeOwner,nodeTyped⟩ := sourceTreeAddNode_privateCursor storage owned typed treeNode
        have edgeTyped := sourceTreeAddEdge_privateCursor nodeStorage nodeOwner nodeTyped nodeField treeEdge
        exact Or.inr ⟨address,receiver,index,equal,nodeOwner,edgeTyped⟩
    obtain ⟨parentTuple,parentPending⟩ := sourceRebuildPendingStack_push edgeStorage.core.live edgePending edgeCursor parentPush
    have parentHistory := sourceRebuildTuplePush_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) parentPush
    have parentStorage := maintainedHistory_projection edgeStorage parentHistory
    obtain ⟨childTuple,childPending⟩ := sourceRebuildPendingStack_push parentStorage.core.live parentPending (Or.inl rfl) childPush
    exact ⟨parentTuple,childTuple,by simpa [List.append_assoc] using childPending⟩

end LNF.Reducible.DfsD3
