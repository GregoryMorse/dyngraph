module

public import LNF.Reducible.SourceRebuildSemanticRowScans

public section

/-! Necessary loop dependency: actual preparation and native scan preserve
    private8 root-list contents using the original ownership guards. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem rootListAppendFrame {owners : StorageOwners} {heap after : Heap}
    {address cursor : Nat} {role : StorageRole} {value : Value}
    (owned : owners address = some role) (cursorOwned : owners cursor = some (.privateStorage 8))
    (different : (.privateStorage 8) ≠ role)
    (run : arrayAppend heap (.reference address) value = some after) : after cursor = heap cursor := by
  have actual := run
  cases typed : heap address <;> simp [arrayAppend,typed] at run
  rename_i object
  cases object <;> try simp at run
  exact arrayAppend_roleFrame typed owned actual cursor _ cursorOwned different

private theorem rootListRemoveFrame {owners : StorageOwners} {heap after : Heap}
    {address cursor : Nat} {role : StorageRole} {value : Value}
    (owned : owners address = some role) (cursorOwned : owners cursor = some (.privateStorage 8))
    (different : (.privateStorage 8) ≠ role)
    (run : arrayRemove heap (.reference address) value = some after) : after cursor = heap cursor := by
  have actual := run
  cases typed : heap address <;> simp [arrayRemove,typed] at run
  rename_i object
  cases object <;> try simp at run
  rw [arrayRemove_result typed actual]
  exact replaceOwned_roleFrame _ owned cursor _ cursorOwned different

private theorem sourceTreeAddNode_privateRootList {before after : OwnedHeap}
    {tree children intervals reverse graph cell cursor : Nat} {node : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners cursor = some (.privateStorage 8))
    (typed : before.heap cursor = some (.array values))
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    after.owners cursor = some (.privateStorage 8) ∧ after.heap cursor = some (.array values) := by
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
    exact ⟨cursorOwned,(appendFrame cursor (.privateStorage 8) cursorOwned (by simp)).trans parentTyped⟩


private theorem sourceTreeAddEdge_privateRootList {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph cursor : Nat} {source target root : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners cursor = some (.privateStorage 8))
    (typed : before.heap cursor = some (.array values))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) :
    after cursor = some (.array values) := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    obtain ⟨rootCell,reference,rootOwned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    exact (rootListAppendFrame rootOwned owned (by decide) append).trans typed
  | realReturn different body depthFalse checkFalse =>
    cases body with
    | virtualAppend header virtual rootRead append =>
      obtain ⟨rootCell,reference,rootOwned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
      rw [reference] at append
      exact (rootListAppendFrame rootOwned owned (by decide) append).trans typed
    | @real successorDictionary rootChildren currentChildren dictionary h1 h2 finalHeap header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
      have same : successorDictionary = .reference children := Option.some.inj (successorRead.symm.trans childField)
      subst successorDictionary
      obtain ⟨rootCell,rootValues,reference,rootOwned,rootTyped⟩ := storage.core.children.cells root rootChildren rootRead
      rw [reference] at erase
      have first := rootListRemoveFrame rootOwned owned (by simp) erase
      have current := maintainedStorage_array storage (arrayRemove_mutation _ _ _ _ erase)
      obtain ⟨childCell,childValues,childReference,childOwned,childTyped⟩ := current.core.children.cells source currentChildren childrenRead
      rw [childReference] at append
      have second := rootListAppendFrame childOwned owned (by simp) append
      exact (dictionaryWrite_array_frame (second.trans (first.trans typed)) assign).trans
        (second.trans (first.trans typed))

private theorem sourceRebuildTuplePush_privateRootList {before after : OwnedHeap}
    {stack cursor : Nat} {node : Int} {pre : Value} {values : List Value}
    (live : StorageLive before)
    (stackOwned : before.owners stack = some privateStackRole)
    (owned : before.owners cursor = some (.privateStorage 8))
    (typed : before.heap cursor = some (.array values))
    (run : SourceRebuildTuplePushRun stack node pre before after) :
    after.owners cursor = some (.privateStorage 8) ∧ after.heap cursor = some (.array values) := by
  have separate := storage_roles_separate before.owners cursor stack (.privateStorage 8) privateStackRole owned stackOwned (by decide)
  have contents := sourceRebuildTuplePush_arrayFrame typed separate run
  cases run with
  | push allocate append => exact ⟨(allocateOwned_old_frame live owned allocate).2.trans owned,contents⟩

private theorem sourceRebuildDescend_privateRootList {before after : OwnedHeap}
    {tree children intervals reverse graph stack cursor : Nat} {parent child : Int} {pre : Value} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (owned : before.owners cursor = some (.privateStorage 8))
    (typed : before.heap cursor = some (.array values))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    after.owners cursor = some (.privateStorage 8) ∧ after.heap cursor = some (.array values) := by
  cases run with
  | @descend nodeAdded parentPushed finalState edgeHeap childCell root treeNode treeEdge parentPush childPush =>
    obtain ⟨nodeOwner,nodeTyped⟩ := sourceTreeAddNode_privateRootList storage owned typed treeNode
    have nodeHistory := sourceTreeAddNode_history storage treeNode
    have nodeStorage := maintainedHistory_projection storage nodeHistory
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped nodeHistory
    have nodeField : readAttribute nodeAdded.heap (.reference tree) "succ" = some (.reference children) := by
      simpa only [readAttribute,frame] using childField
    have edgeTyped := sourceTreeAddEdge_privateRootList nodeStorage nodeOwner nodeTyped nodeField treeEdge
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage treeEdge
    have nodeStack := maintainedHistory_existingOwner storage stackOwned nodeHistory
    obtain ⟨parentOwner,parentTyped⟩ := sourceRebuildTuplePush_privateRootList edgeStorage.core.live nodeStack nodeOwner edgeTyped parentPush
    have parentHistory := sourceRebuildTuplePush_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) parentPush
    have parentStorage := maintainedHistory_projection edgeStorage parentHistory
    have parentStack := maintainedHistory_existingOwner edgeStorage nodeStack parentHistory
    exact sourceRebuildTuplePush_privateRootList parentStorage.core.live parentStack parentOwner parentTyped childPush

private theorem exitPrivateArrayFrame {before after : OwnedHeap}
    {tree children intervals reverse graph tuple token : Nat} {node time : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners tuple = some (.privateStorage token))
    (typed : before.heap tuple = some (.array values))
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    after.owners tuple = some (.privateStorage token) ∧ after.heap tuple = some (.array values) := by
  cases run with
  | exit lookup slot reverseWrite =>
    obtain ⟨clock⟩ := storage.core.clock
    obtain ⟨address,reference,cellOwned⟩ := clock.cellsOwned node _ lookup
    rw [reference] at slot
    have actual := slot
    cases cellTyped : before.heap address <;> simp [arraySet,cellTyped] at slot
    rename_i object
    cases object <;> try simp at slot
    have first := arraySet_roleFrame cellTyped cellOwned actual
    have tupleTyped := (first tuple (.privateStorage token) owned (by simp)).trans typed
    exact ⟨owned,(dictionaryWrite_array_frame tupleTyped reverseWrite).trans tupleTyped⟩

theorem sourceRebuildPrepare_rootListFrame {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {node time nextTime : Int}
    {pre prepared : Value} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners allsources = some (.privateStorage 8))
    (typed : before.heap allsources = some (.array values))
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
      before prepared nextTime after) :
    after.owners allsources = some (.privateStorage 8) ∧ after.heap allsources = some (.array values) := by
  have afterOwned := maintainedHistory_existingOwner storage owned (sourceRebuildPrepare_history storage run)
  refine ⟨afterOwned,?_⟩
  cases run with
  | fresh pending clock iterator =>
    have enteredTyped := sourceRebuildEnterClock_arrayContents typed clock
    cases iterator with
    | native mode source allocate => exact (allocateOwned_existingObjects allocate _ _ enteredTyped).trans enteredTyped
    | sorted mode source keys enumeration allocate => cases mode
  | resume => exact typed

theorem sourceRebuildScan_rootListFrame {before after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited cursor localIndex : Nat}
    {node time finalTime index : Int} {receiver : Value} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners allsources = some (.privateStorage 8))
    (typed : before.heap allsources = some (.array values))
    (stackOwned : before.owners stack = some privateStackRole)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer index]))
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none node time
      (.reference cursor) localIndex before finalTime after) :
    after.owners allsources = some (.privateStorage 8) ∧ after.heap allsources = some (.array values) := by
  induction run generalizing index with
  | @skip localIndex before after nextHeap child finalTime next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have separate := storage_roles_separate _ allsources cursor (.privateStorage 8)
      (.privateStorage 11) owned cursorOwned (by decide)
    have nextTyped : nextHeap allsources = some (.array values) := by
      cases next with
      | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
        rw [arraySet_result cursorTyped advance]
        exact (replaceObject_other _ _ _ _ separate).trans typed
      | sortedYield mode => cases mode
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    exact ih current owned nextTyped stackOwned cursorOwned
      (sourceRebuildNativeNext_cursorContents cursorTyped next)
      (by simpa only [readAttribute,frame] using field)
  | @child localIndex before after nextHeap child next guard descend =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have separate := storage_roles_separate _ allsources cursor (.privateStorage 8)
      (.privateStorage 11) owned cursorOwned (by decide)
    have nextTyped : nextHeap allsources = some (.array values) := by
      cases next with
      | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
        rw [arraySet_result cursorTyped advance]
        exact (replaceObject_other _ _ _ _ separate).trans typed
      | sortedYield mode => cases mode
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    exact sourceRebuildDescend_privateRootList current stackOwned owned nextTyped
      (by simpa only [readAttribute,frame] using field) descend
  | @exhausted localIndex before after nextHeap next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have identical : nextHeap = before.heap := by
      cases next with
      | nativeDone => rfl
      | sortedDone mode => cases mode
    exact exitPrivateArrayFrame current owned (by simpa only [identical] using typed) clock

end LNF.Reducible.DfsD3
