module

public import LNF.Reducible.SourceRebuildPendingFrontier

public section

/-! Existing pending tuples survive actual descent, pop and native advance. The BEFORE successor
    field binds the actual tree receiver to its maintained child registry. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem tupleAppendFrame {owners : StorageOwners} {heap after : Heap}
    {address cursor : Nat} {role : StorageRole} {value : Value}
    (owned : owners address = some role) (cursorOwned : owners cursor = some (.privateStorage 12))
    (different : (.privateStorage 12) ≠ role)
    (run : arrayAppend heap (.reference address) value = some after) : after cursor = heap cursor := by
  have actual := run
  cases typed : heap address <;> simp [arrayAppend,typed] at run
  rename_i object
  cases object <;> try simp at run
  exact arrayAppend_roleFrame typed owned actual cursor _ cursorOwned different

private theorem tupleRemoveFrame {owners : StorageOwners} {heap after : Heap}
    {address cursor : Nat} {role : StorageRole} {value : Value}
    (owned : owners address = some role) (cursorOwned : owners cursor = some (.privateStorage 12))
    (different : (.privateStorage 12) ≠ role)
    (run : arrayRemove heap (.reference address) value = some after) : after cursor = heap cursor := by
  have actual := run
  cases typed : heap address <;> simp [arrayRemove,typed] at run
  rename_i object
  cases object <;> try simp at run
  rw [arrayRemove_result typed actual]
  exact replaceOwned_roleFrame _ owned cursor _ cursorOwned different

theorem sourceTreeAddNode_existingTupleFrame {before after : OwnedHeap}
    {tree children intervals reverse graph cell cursor : Nat} {node : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners cursor = some (.privateStorage 12))
    (typed : before.heap cursor = some (.array values))
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    after.owners cursor = some (.privateStorage 12) ∧ after.heap cursor = some (.array values) := by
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
    have cursorOwned := allocatedFrame.2.trans owned
    exact ⟨cursorOwned,(appendFrame cursor (.privateStorage 12) cursorOwned (by simp)).trans parentTyped⟩


theorem sourceTreeAddEdge_existingTupleFrame {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph cursor : Nat} {source target root : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners cursor = some (.privateStorage 12))
    (typed : before.heap cursor = some (.array values))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) :
    after cursor = some (.array values) := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    obtain ⟨rootCell,reference,rootOwned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    exact (tupleAppendFrame rootOwned owned (by decide) append).trans typed
  | realReturn different body depthFalse checkFalse =>
    cases body with
    | virtualAppend header virtual rootRead append =>
      obtain ⟨rootCell,reference,rootOwned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
      rw [reference] at append
      exact (tupleAppendFrame rootOwned owned (by decide) append).trans typed
    | @real successorDictionary rootChildren currentChildren dictionary h1 h2 finalHeap header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
      have same : successorDictionary = .reference children := Option.some.inj (successorRead.symm.trans childField)
      subst successorDictionary
      obtain ⟨rootCell,rootValues,reference,rootOwned,rootTyped⟩ := storage.core.children.cells root rootChildren rootRead
      rw [reference] at erase
      have first := tupleRemoveFrame rootOwned owned (by simp) erase
      have current := maintainedStorage_array storage (arrayRemove_mutation _ _ _ _ erase)
      obtain ⟨childCell,childValues,childReference,childOwned,childTyped⟩ := current.core.children.cells source currentChildren childrenRead
      rw [childReference] at append
      have second := tupleAppendFrame childOwned owned (by simp) append
      exact (dictionaryWrite_array_frame (second.trans (first.trans typed)) assign).trans
        (second.trans (first.trans typed))

theorem sourceRebuildTuplePush_existingTupleFrame {before after : OwnedHeap}
    {stack cursor : Nat} {node : Int} {pre : Value} {values : List Value}
    (live : StorageLive before)
    (stackOwned : before.owners stack = some privateStackRole)
    (owned : before.owners cursor = some (.privateStorage 12))
    (typed : before.heap cursor = some (.array values))
    (run : SourceRebuildTuplePushRun stack node pre before after) :
    after.owners cursor = some (.privateStorage 12) ∧ after.heap cursor = some (.array values) := by
  have separate := storage_roles_separate before.owners cursor stack (.privateStorage 12) privateStackRole owned stackOwned (by decide)
  have contents := sourceRebuildTuplePush_arrayFrame typed separate run
  cases run with
  | push allocate append => exact ⟨(allocateOwned_old_frame live owned allocate).2.trans owned,contents⟩

theorem sourceRebuildDescend_existingTupleFrame {before after : OwnedHeap}
    {tree children intervals reverse graph stack cursor : Nat} {parent child : Int} {pre : Value} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (owned : before.owners cursor = some (.privateStorage 12))
    (typed : before.heap cursor = some (.array values))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    after.owners cursor = some (.privateStorage 12) ∧ after.heap cursor = some (.array values) := by
  cases run with
  | @descend nodeAdded parentPushed finalState edgeHeap childCell root treeNode treeEdge parentPush childPush =>
    obtain ⟨nodeOwner,nodeTyped⟩ := sourceTreeAddNode_existingTupleFrame storage owned typed treeNode
    have nodeHistory := sourceTreeAddNode_history storage treeNode
    have nodeStorage := maintainedHistory_projection storage nodeHistory
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped nodeHistory
    have nodeField : readAttribute nodeAdded.heap (.reference tree) "succ" = some (.reference children) := by
      simpa only [readAttribute,frame] using childField
    have edgeTyped := sourceTreeAddEdge_existingTupleFrame nodeStorage nodeOwner nodeTyped nodeField treeEdge
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage treeEdge
    have nodeStack := maintainedHistory_existingOwner storage stackOwned nodeHistory
    obtain ⟨parentOwner,parentTyped⟩ := sourceRebuildTuplePush_existingTupleFrame edgeStorage.core.live nodeStack nodeOwner edgeTyped parentPush
    have parentHistory := sourceRebuildTuplePush_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) parentPush
    have parentStorage := maintainedHistory_projection edgeStorage parentHistory
    have parentStack := maintainedHistory_existingOwner edgeStorage nodeStack parentHistory
    exact sourceRebuildTuplePush_existingTupleFrame parentStorage.core.live parentStack parentOwner parentTyped childPush

theorem sourceRebuildPop_existingTupleFrame {before : OwnedHeap} {after : Heap}
    {stack tuple : Nat} {popped : Value} {values : List Value}
    (stackOwned : before.owners stack = some privateStackRole)
    (owned : before.owners tuple = some (.privateStorage 12))
    (typed : before.heap tuple = some (.array values))
    (run : arrayPopLast before.heap (.reference stack) = some (popped,after)) :
    after tuple = some (.array values) := by
  have separate := storage_roles_separate before.owners tuple stack (.privateStorage 12)
    privateStackRole owned stackOwned (by decide)
  cases stackRead : before.heap stack <;> simp [arrayPopLast,stackRead] at run
  rename_i object
  cases object <;> try simp at run
  rename_i stackValues
  cases reversed : stackValues.reverse <;> simp [reversed] at run
  obtain ⟨rfl,rfl⟩ := run
  exact (replaceObject_other _ _ _ _ separate).trans typed

theorem sourceRebuildNativeNext_existingTupleFrame {before : OwnedHeap} {after : Heap}
    {cursor tuple localIndex : Nat} {receiver : Value} {index : Int}
    {values : List Value} {result : Option Int}
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (owned : before.owners tuple = some (.privateStorage 12))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer index]))
    (typed : before.heap tuple = some (.array values))
    (run : SourceRebuildNextRun none (.reference cursor) localIndex before.heap result after) :
    after tuple = some (.array values) := by
  have separate := storage_roles_separate before.owners tuple cursor (.privateStorage 12)
    (.privateStorage 11) owned cursorOwned (by decide)
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    rw [arraySet_result cursorTyped advance]
    exact (replaceObject_other _ _ _ _ separate).trans typed
  | nativeDone => exact typed
  | sortedYield mode => cases mode
  | sortedDone mode => cases mode

end LNF.Reducible.DfsD3
