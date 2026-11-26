module

public import LNF.Reducible.SourceRebuildCursorProtection

public section

/-! Saved private arrays survive actual descent. Stack separation is an explicit
    BEFORE token constraint; tree targets come from actual maintained reads. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem cursorAppendFrame {owners : StorageOwners} {heap after : Heap}
    {address cursor savedToken : Nat} {role : StorageRole} {value : Value}
    (owned : owners address = some role) (cursorOwned : owners cursor = some (.privateStorage savedToken))
    (different : (.privateStorage savedToken) ≠ role)
    (run : arrayAppend heap (.reference address) value = some after) : after cursor = heap cursor := by
  have actual := run
  cases typed : heap address <;> simp [arrayAppend,typed] at run
  rename_i object
  cases object <;> try simp at run
  exact arrayAppend_roleFrame typed owned actual cursor _ cursorOwned different

private theorem cursorRemoveFrame {owners : StorageOwners} {heap after : Heap}
    {address cursor savedToken : Nat} {role : StorageRole} {value : Value}
    (owned : owners address = some role) (cursorOwned : owners cursor = some (.privateStorage savedToken))
    (different : (.privateStorage savedToken) ≠ role)
    (run : arrayRemove heap (.reference address) value = some after) : after cursor = heap cursor := by
  have actual := run
  cases typed : heap address <;> simp [arrayRemove,typed] at run
  rename_i object
  cases object <;> try simp at run
  rw [arrayRemove_result typed actual]
  exact replaceOwned_roleFrame _ owned cursor _ cursorOwned different

theorem sourceTreeAddNode_savedArray {before after : OwnedHeap}
    {tree children intervals reverse graph cell cursor savedToken : Nat} {node : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners cursor = some (.privateStorage savedToken))
    (typed : before.heap cursor = some (.array values))
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    after.owners cursor = some (.privateStorage savedToken) ∧ after.heap cursor = some (.array values) := by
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
    exact ⟨cursorOwned,(appendFrame cursor (.privateStorage savedToken) cursorOwned (by simp)).trans parentTyped⟩


theorem sourceTreeAddEdge_savedArray {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph cursor savedToken : Nat} {source target root : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners cursor = some (.privateStorage savedToken))
    (typed : before.heap cursor = some (.array values))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) :
    after cursor = some (.array values) := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    obtain ⟨rootCell,reference,rootOwned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    exact (cursorAppendFrame rootOwned owned (by simp) append).trans typed
  | realReturn different body depthFalse checkFalse =>
    cases body with
    | virtualAppend header virtual rootRead append =>
      obtain ⟨rootCell,reference,rootOwned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
      rw [reference] at append
      exact (cursorAppendFrame rootOwned owned (by simp) append).trans typed
    | @real successorDictionary rootChildren currentChildren dictionary h1 h2 finalHeap header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
      have same : successorDictionary = .reference children := Option.some.inj (successorRead.symm.trans childField)
      subst successorDictionary
      obtain ⟨rootCell,rootValues,reference,rootOwned,rootTyped⟩ := storage.core.children.cells root rootChildren rootRead
      rw [reference] at erase
      have first := cursorRemoveFrame rootOwned owned (by simp) erase
      have current := maintainedStorage_array storage (arrayRemove_mutation _ _ _ _ erase)
      obtain ⟨childCell,childValues,childReference,childOwned,childTyped⟩ := current.core.children.cells source currentChildren childrenRead
      rw [childReference] at append
      have second := cursorAppendFrame childOwned owned (by simp) append
      exact (dictionaryWrite_array_frame (second.trans (first.trans typed)) assign).trans
        (second.trans (first.trans typed))

theorem sourceRebuildTuplePush_savedArray {before after : OwnedHeap}
    {stack cursor savedToken : Nat} {node : Int} {pre : Value} {values : List Value}
    (live : StorageLive before)
    (stackOwned : before.owners stack = some privateStackRole)
    (owned : before.owners cursor = some (.privateStorage savedToken))
    (notStack : savedToken ≠ 2)
    (typed : before.heap cursor = some (.array values))
    (run : SourceRebuildTuplePushRun stack node pre before after) :
    after.owners cursor = some (.privateStorage savedToken) ∧ after.heap cursor = some (.array values) := by
  have separate := storage_roles_separate before.owners cursor stack (.privateStorage savedToken) privateStackRole owned stackOwned (by simpa [privateStackRole] using notStack)
  have contents := sourceRebuildTuplePush_arrayFrame typed separate run
  cases run with
  | push allocate append => exact ⟨(allocateOwned_old_frame live owned allocate).2.trans owned,contents⟩

theorem sourceRebuildDescend_savedArray {before after : OwnedHeap}
    {tree children intervals reverse graph stack cursor savedToken : Nat} {parent child : Int} {pre : Value} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (owned : before.owners cursor = some (.privateStorage savedToken))
    (notStack : savedToken ≠ 2)
    (typed : before.heap cursor = some (.array values))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    after.owners cursor = some (.privateStorage savedToken) ∧ after.heap cursor = some (.array values) := by
  cases run with
  | @descend nodeAdded parentPushed finalState edgeHeap childCell root treeNode treeEdge parentPush childPush =>
    obtain ⟨nodeOwner,nodeTyped⟩ := sourceTreeAddNode_savedArray storage owned typed treeNode
    have nodeHistory := sourceTreeAddNode_history storage treeNode
    have nodeStorage := maintainedHistory_projection storage nodeHistory
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped nodeHistory
    have nodeField : readAttribute nodeAdded.heap (.reference tree) "succ" = some (.reference children) := by
      simpa only [readAttribute,frame] using childField
    have edgeTyped := sourceTreeAddEdge_savedArray nodeStorage nodeOwner nodeTyped nodeField treeEdge
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage treeEdge
    have nodeStack := maintainedHistory_existingOwner storage stackOwned nodeHistory
    obtain ⟨parentOwner,parentTyped⟩ := sourceRebuildTuplePush_savedArray edgeStorage.core.live nodeStack nodeOwner notStack edgeTyped parentPush
    have parentHistory := sourceRebuildTuplePush_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) parentPush
    have parentStorage := maintainedHistory_projection edgeStorage parentHistory
    have parentStack := maintainedHistory_existingOwner edgeStorage nodeStack parentHistory
    exact sourceRebuildTuplePush_savedArray parentStorage.core.live parentStack parentOwner notStack parentTyped childPush

end LNF.Reducible.DfsD3
