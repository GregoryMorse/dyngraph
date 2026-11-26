module

public import LNF.Reducible.SourceDeletionClearParentNil

public section

/-! Actual deletion candidate and mutable selector parent nil values. The
    current integer-parent read excludes the nil target; selector correctness
    and a desired after forest/oracle are not assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceDeletionCandidate_parentNil {before after : OwnedHeap} {tree intervals reverse graph ci vc visited stack frame parents : Nat}
    {node child nilRoot : Int} {newFrame : Option Nat}
    (field : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (nilParents : ParentNilContents before.heap parents nilRoot)
    (run : SourceDeletionCandidateRun tree intervals reverse graph ci vc visited stack frame node child before newFrame after) :
    ParentNilContents after.heap parents nilRoot := by
  cases run with
  | graphAbsent => exact nilParents
  | graphVisited => exact nilParents
  | treeSkip => exact nilParents
  | treePush mode included storePending triggerRead rootRead push =>
    exact sourceDeletionPush_parentNil (parentNilContents_privateWrite nilParents storePending) push
  | @graphPush removed added pending dictionary parent sourceRoot trigger previousRoot childFrame afterHeap mode member visitedRead parentField parentRead remove add storePending triggerRead rootRead push =>
    obtain ⟨view,address⟩ := parentNilContents_parentView nilParents field
    have viewNil : ParentNilContents before.heap view.address nilRoot := by simpa [address] using nilParents
    have same : _ = Value.reference view.address := Option.some.inj (parentField.symm.trans view.fieldRead)
    have actualRead := parentRead
    rw [same] at actualRead
    have removedNil := sourceTreeRemoveEdge_parentNil_ofIntegerRead view viewNil actualRead remove
    have core : TreeRemoveCoreRun before.heap (.reference tree) parent child sourceRoot removed := by
      cases remove with
      | returned body depthFalse checkFalse => exact body
    obtain ⟨next,nextAddress,effect⟩ := treeRemoveCore_parent _ _ _ view core
    have nextNil : ParentNilContents removed next.address nilRoot := by simpa [nextAddress] using removedNil
    have addedNil := sourceTreeAddEdge_parentNil_anyNilRoot next nextNil add
    have final := sourceDeletionPush_parentNil (parentNilContents_privateWrite addedNil storePending) push
    simpa [nextAddress,address] using final

theorem sourceOrderedTreeAdd_parentNil {heap after : Heap} {tree : Nat} {source target sourceRoot nilRoot : Int} {method : OrderedTreeInsertion}
    (view : ParentDictionaryView heap (.reference tree)) (nilParents : ParentNilContents heap view.address nilRoot)
    (run : SourceDefaultOrderedTreeAddRun method heap tree source target sourceRoot after) : ParentNilContents after view.address nilRoot := by
  cases run with
  | virtualReturn header virtual rootField firstInsert firstSuccessors firstChildren erase secondSuccessors secondChildren secondInsert =>
    exact parentNilContents_array
      (parentNilContents_array (parentNilContents_array nilParents (orderedTreeInsert_mutation firstInsert)) (arrayRemove_mutation _ _ _ _ erase))
      (orderedTreeInsert_mutation secondInsert)
  | realReturn header nonVirtual firstSuccessors rootRead rootLookup erase secondSuccessors sourceLookup insert parentField parentWrite depthFalse checkFalse =>
    have headerField : header.parentDictionary = .reference view.address := Option.some.inj (header.parentRead.symm.trans view.fieldRead)
    have read := header.unparented
    rw [headerField] at read
    have realTarget := parentIntegerRead_notNilRoot view nilParents read
    let first := parentDictionary_afterArray view (arrayRemove_mutation _ _ _ _ erase)
    let second := parentDictionary_afterArray first (orderedTreeInsert_mutation insert)
    have currentNil := parentNilContents_array (parentNilContents_array nilParents (arrayRemove_mutation _ _ _ _ erase)) (orderedTreeInsert_mutation insert)
    have same : _ = Value.reference second.address := Option.some.inj (parentField.symm.trans second.fieldRead)
    rw [same] at parentWrite
    exact parentNilContents_write (value := .integer source) currentNil realTarget (by intro equal; cases equal) parentWrite

theorem sourceLocateNextTrigger_parentNil {before after : OwnedHeap} {tree children intervals reverse graph pred vc parents : Nat}
    {source target nextTrigger nextRoot nilRoot : Int} {trigger previousRoot : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (field : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (nilParents : ParentNilContents before.heap parents nilRoot)
    (run : SourceLocateNextTriggerRun tree children intervals reverse pred vc source target trigger previousRoot before nextTrigger nextRoot after) :
    ParentNilContents after.heap parents nilRoot := by
  cases run with
  | @locate cached removed afterHeap cache selected previous parent sourceRoot dictionary nextRoot cacheAllocate selection reverseRead parentField parentRead remove add lca =>
    obtain ⟨attributes,attributeOrder,treeTyped⟩ := storage.core.fields.attributes
    have cacheField := (existingObjects_attribute (allocateOwned_existingObjects cacheAllocate) treeTyped "pred").trans field
    have cachedNil := parentNilContents_existingFrame nilParents (allocateOwned_existingObjects cacheAllocate)
    obtain ⟨view,address⟩ := parentNilContents_parentView cachedNil cacheField
    have viewNil : ParentNilContents cached.heap view.address nilRoot := by simpa [address] using cachedNil
    have same : _ = Value.reference view.address := Option.some.inj (parentField.symm.trans view.fieldRead)
    have actualRead := parentRead
    rw [same] at actualRead
    have removedNil := sourceTreeRemoveEdge_parentNil_ofIntegerRead view viewNil actualRead remove
    have core : TreeRemoveCoreRun cached.heap (.reference tree) parent selected.trigger sourceRoot removed := by
      cases remove with
      | returned body depthFalse checkFalse => exact body
    obtain ⟨next,nextAddress,effect⟩ := treeRemoveCore_parent _ _ _ view core
    have nextNil : ParentNilContents removed next.address nilRoot := by simpa [nextAddress] using removedNil
    have result := sourceOrderedTreeAdd_parentNil next nextNil add
    simpa [nextAddress,address] using result

end LNF.Reducible.DfsD3
