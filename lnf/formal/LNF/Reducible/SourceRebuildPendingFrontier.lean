module

public import LNF.Reducible.SourceRebuildCursorProtection
import LNF.Reducible.SourceRebuildExhaustionCoverage
import LNF.Reducible.SourceRebuildSemanticNext

public section

/-! Actual native allocation and descent bind suspended cursors and pending
    parent/child tuples to concrete source objects, including existing stack rows. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildPre_nativeCursorOwned {before after : OwnedHeap}
    {graph allsources : Nat} {node : Int} {pre : Value}
    (run : SourceRebuildPreRun graph allsources none node before pre after) :
    ∃ address receiver, pre = .reference address ∧
      after.owners address = some (.privateStorage 11) ∧
      after.heap address = some (.array [receiver,.integer 0]) ∧ before.heap address = none := by
  cases run with
  | native mode source allocate =>
    exact ⟨_,_,rfl,(allocateOwned_new_role allocate).1,(allocateOwned_new_role allocate).2,allocateOwned_fresh allocate⟩
  | sorted mode => cases mode

private theorem stackAppendFrame {owners : StorageOwners} {heap after : Heap}
    {address stack : Nat} {role : StorageRole} {value : Value}
    (owned : owners address = some role) (stackOwned : owners stack = some (.privateStorage 2))
    (different : (.privateStorage 2) ≠ role)
    (run : arrayAppend heap (.reference address) value = some after) : after stack = heap stack := by
  have actual := run
  cases typed : heap address <;> simp [arrayAppend,typed] at run
  rename_i object
  cases object <;> try simp at run
  exact arrayAppend_roleFrame typed owned actual stack _ stackOwned different

private theorem stackRemoveFrame {owners : StorageOwners} {heap after : Heap}
    {address stack : Nat} {role : StorageRole} {value : Value}
    (owned : owners address = some role) (stackOwned : owners stack = some (.privateStorage 2))
    (different : (.privateStorage 2) ≠ role)
    (run : arrayRemove heap (.reference address) value = some after) : after stack = heap stack := by
  have actual := run
  cases typed : heap address <;> simp [arrayRemove,typed] at run
  rename_i object
  cases object <;> try simp at run
  rw [arrayRemove_result typed actual]
  exact replaceOwned_roleFrame _ owned stack _ stackOwned different

theorem sourceTreeAddEdge_privateStack {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph stack : Nat} {source target root : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners stack = some (.privateStorage 2))
    (typed : before.heap stack = some (.array values))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) :
    after stack = some (.array values) := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    obtain ⟨rootCell,reference,rootOwned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    exact (stackAppendFrame rootOwned owned (by decide) append).trans typed
  | realReturn different body depthFalse checkFalse =>
    cases body with
    | virtualAppend header virtual rootRead append =>
      obtain ⟨rootCell,reference,rootOwned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
      rw [reference] at append
      exact (stackAppendFrame rootOwned owned (by decide) append).trans typed
    | @real successorDictionary rootChildren currentChildren dictionary h1 h2 finalHeap header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
      have same : successorDictionary = .reference children := Option.some.inj (successorRead.symm.trans childField)
      subst successorDictionary
      obtain ⟨rootCell,rootValues,reference,rootOwned,rootTyped⟩ := storage.core.children.cells root rootChildren rootRead
      rw [reference] at erase
      have first := stackRemoveFrame rootOwned owned (by simp) erase
      have current := maintainedStorage_array storage (arrayRemove_mutation _ _ _ _ erase)
      obtain ⟨childCell,childValues,childReference,childOwned,childTyped⟩ := current.core.children.cells source currentChildren childrenRead
      rw [childReference] at append
      have second := stackAppendFrame childOwned owned (by simp) append
      exact (dictionaryWrite_array_frame (second.trans (first.trans typed)) assign).trans
        (second.trans (first.trans typed))


theorem sourceRebuildDescend_pendingTuples {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {parent child : Int} {pre : Value} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners stack = some privateStackRole)
    (typed : before.heap stack = some (.array values))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    ∃ parentTuple childTuple,
      parentTuple ≠ stack ∧ childTuple ≠ stack ∧ parentTuple ≠ childTuple ∧
      after.heap parentTuple = some (.array [.integer parent,pre]) ∧
      after.heap childTuple = some (.array [.integer child,.none]) ∧
      after.heap stack = some (.array (values ++ [.reference parentTuple,.reference childTuple])) := by
  cases run with
  | @descend nodeAdded parentPushed finalState edgeHeap childCell root treeNode treeEdge parentPush childPush =>
    obtain ⟨nodeOwner,nodeTyped⟩ := sourceTreeAddNode_privateStack storage owned typed treeNode
    have nodeHistory := sourceTreeAddNode_history storage treeNode
    have nodeStorage := maintainedHistory_projection storage nodeHistory
    obtain ⟨entries,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped nodeHistory
    have nodeField : readAttribute nodeAdded.heap (.reference tree) "succ" = some (.reference children) := by
      simpa only [readAttribute,frame] using childField
    have edgeTyped := sourceTreeAddEdge_privateStack nodeStorage nodeOwner nodeTyped nodeField treeEdge
    obtain ⟨parentTuple,parentSeparate,parentOwner,parentTyped,parentStack⟩ := sourceRebuildTuplePush_contents edgeTyped parentPush
    have parentAfter := sourceRebuildTuplePush_arrayFrame parentTyped parentSeparate childPush
    cases childPush with
    | @push allocated afterHeap childTuple allocate append =>
      have fresh := allocateOwned_fresh allocate
      have childSeparate : childTuple ≠ stack := by
        intro same
        rw [same,parentStack] at fresh
        cases fresh
      have distinct : parentTuple ≠ childTuple := by
        intro same
        rw [← same,parentTyped] at fresh
        cases fresh
      have stackRead := (allocateOwned_existingObjects allocate stack _ parentStack).trans parentStack
      have newRead := allocateOwned_new_role allocate
      simp only [arrayAppend,stackRead,Option.some.injEq] at append
      subst afterHeap
      exact ⟨parentTuple,childTuple,parentSeparate,childSeparate,distinct,parentAfter,
        (replaceObject_other _ _ _ _ childSeparate).trans newRead.2,
        by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact replaceObject_at _ _ _⟩

theorem sourceRebuildNativeNext_descentFrontier {before after : OwnedHeap} {advanced : Heap}
    {tree children intervals reverse graph stack cursor localIndex : Nat}
    {parent child index : Int} {receiver : Value} {stackValues rowValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (stackTyped : before.heap stack = some (.array stackValues))
    (owned : before.owners cursor = some (.privateStorage 11))
    (typed : before.heap cursor = some (.array [receiver,.integer index]))
    (contents : sourceRebuildIterable before.heap receiver = some rowValues)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (next : SourceRebuildNextRun none (.reference cursor) localIndex before.heap (some child) advanced)
    (descend : SourceRebuildDescendRun tree children stack parent child (.reference cursor)
      ⟨advanced,before.owners⟩ after) :
    0 ≤ index ∧ rowValues[index.toNat]? = some (.integer child) ∧
      after.owners cursor = some (.privateStorage 11) ∧
      after.heap cursor = some (.array [receiver,.integer (index + 1)]) ∧
      ∃ parentTuple childTuple,
        parentTuple ≠ stack ∧ childTuple ≠ stack ∧ parentTuple ≠ childTuple ∧
        after.heap parentTuple = some (.array [.integer parent,.reference cursor]) ∧
        after.heap childTuple = some (.array [.integer child,.none]) ∧
        after.heap stack = some (.array (stackValues ++ [.reference parentTuple,.reference childTuple])) := by
  have mutation : ArrayMutation before.heap advanced := by
    cases next with
    | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance => exact arraySet_mutation advance
    | sortedYield mode => cases mode
  have advancedStorage := maintainedStorage_array storage mutation
  have advancedTyped : advanced cursor = some (.array [receiver,.integer (index + 1)]) := by
    simpa using sourceRebuildNativeNext_cursorContents typed next
  have separate := storage_roles_separate before.owners stack cursor privateStackRole (.privateStorage 11)
    stackOwned owned (by decide)
  have advancedStack : advanced stack = some (.array stackValues) := by
    cases next with
    | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
      have actual := arraySet_result typed advance
      rw [actual]
      exact (replaceObject_other _ _ _ _ separate).trans stackTyped
    | sortedYield mode => cases mode
  obtain ⟨entries,order,attributeTyped⟩ := storage.core.fields.attributes
  have attributes := arrayMutation_attributes _ _ mutation _ _ _ attributeTyped
  have advancedField : readAttribute advanced (.reference tree) "succ" = some (.reference children) := by
    simpa only [readAttribute,attributes] using childField
  obtain ⟨cursorOwner,cursorTyped⟩ := sourceRebuildDescend_privateCursor advancedStorage stackOwned owned advancedTyped advancedField descend
  have tuples := sourceRebuildDescend_pendingTuples advancedStorage stackOwned advancedStack advancedField descend
  have observation := sourceRebuildNativeNext_rowObservation typed contents next
  exact ⟨observation.1,observation.2,cursorOwner,cursorTyped,tuples⟩

end LNF.Reducible.DfsD3
