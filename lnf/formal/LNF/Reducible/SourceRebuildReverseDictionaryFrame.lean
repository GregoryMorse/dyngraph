module

import LNF.Reducible.SourceCallerRebuildRealCoverage
public import LNF.Reducible.SourceDfsRegistryDictionaryFrame

public section

/-! Actual tree descent preserves the reverse dictionary.
The proof follows owned constructor/tree writes and private stack pushes. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem addCore_dictionaryFrame {owners : StorageOwners} {heap after : Heap}
    {tree : Value} {source target root : Int} {dictionary : Nat} {role : StorageRole}
    {entries : Int → Option Value} {order : List Int}
    (typed : heap dictionary = some (.dictionary entries order))
    (owned : owners dictionary = some role) (different : role ≠ .parentDictionary)
    (parentOwner : FieldStorageOwner owners heap tree "pred" .parentDictionary)
    (run : TreeAddCoreRun heap tree source target root after) : after dictionary = heap dictionary := by
  cases run with
  | virtualAppend header virtual rootRead append =>
    exact arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ typed
  | @real successorDictionary rootChildren children parent h1 h2 final header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
    have first := arrayMutation_dictionary _ _ (arrayRemove_mutation _ _ _ _ erase) _ _ _ typed
    have second := arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ (first.trans typed)
    have parentFrame := (arrayMutation_attribute_read _ _ (arrayAppend_mutation _ _ _ _ append) tree "pred").trans
      (arrayMutation_attribute_read _ _ (arrayRemove_mutation _ _ _ _ erase) tree "pred")
    obtain ⟨address,equal,parentOwned⟩ := parentOwner _ (parentFrame.symm.trans parentRead)
    rw [equal] at assign
    exact (dictionaryWrite_other_owner_frame parentOwned owned different assign).trans (second.trans first)


private theorem node_dictionaryFrame {before after : OwnedHeap}
    {tree children intervals reverse graph dictionary cell : Nat} {node : Int}
    {entries : Int → Option Value} {order : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap dictionary = some (.dictionary entries order))
    (owned : before.owners dictionary = some .reverseDictionary)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    after.heap dictionary = before.heap dictionary := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap root appendRoot rootChildren parents allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have first := allocateOwned_existingObjects allocate _ _ typed
    have allocatedOwned := (allocateOwned_old_frame storage.core.live owned allocate).2.trans owned
    have childOwned := childRegistry_dictionaryOwned storage.core.children
    have allocatedChildOwned := (allocateOwned_old_frame storage.core.live childOwned allocate).2.trans childOwned
    have second := dictionaryWrite_other_owner_frame
      allocatedChildOwned allocatedOwned (by decide) childAssign
    have childRun : OwnedArrayStoreRun before (.reference children) node cell (.childList node) []
        ⟨childHeap,allocated.owners⟩ := .store allocate childAssign
    have childStorage := maintainedStorage_childStore storage childRun
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary)
      childStorage.core.fields (by decide) parentField
    have third := dictionaryWrite_other_owner_frame parentOwned allocatedOwned (by decide) parentAssign
    have last := arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _
      (third.trans (second.trans (first.trans typed)))
    exact last.trans (third.trans (second.trans first))

private theorem edge_dictionaryFrame {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph dictionary : Nat} {source target root : Int}
    {entries : Int → Option Value} {order : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap dictionary = some (.dictionary entries order))
    (owned : before.owners dictionary = some .reverseDictionary)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) :
    after dictionary = before.heap dictionary := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    exact arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ typed
  | realReturn different body depthFalse checkFalse =>
    have parentOwner : FieldStorageOwner before.owners before.heap (.reference tree) "pred" .parentDictionary := by
      intro value read
      exact storage.core.fields.fields "pred" .parentDictionary (by decide) value read
    exact addCore_dictionaryFrame typed owned (by decide) parentOwner body

private theorem tuplePush_dictionaryFrame {before after : OwnedHeap}
    {stack dictionary : Nat} {node : Int} {pre : Value}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap dictionary = some (.dictionary entries order))
    (run : SourceRebuildTuplePushRun stack node pre before after) :
    after.heap dictionary = before.heap dictionary := by
  cases run with
  | push allocate append =>
    have first := allocateOwned_existingObjects allocate _ _ typed
    exact (arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _
      (first.trans typed)).trans first

theorem sourceRebuildDescend_reverseDictionaryFrame {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {parent child : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (reverseType : ∃ entries keys, before.heap reverse = some (.dictionary entries keys))
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    after.heap reverse = before.heap reverse := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
  obtain ⟨entries,keys,typed⟩ := reverseType
  have owned : before.owners reverse = some .reverseDictionary := by simpa only [same] using clock.reverseOwned
  cases run with
  | descend treeNode treeEdge parentPush childPush =>
    have first := node_dictionaryFrame storage typed owned treeNode
    have nodeStorage := sourceTreeAddNode_maintained storage treeNode
    have nodeOwned := maintainedHistory_existingOwner storage owned (sourceTreeAddNode_history storage treeNode)
    have second := edge_dictionaryFrame nodeStorage (first.trans typed) nodeOwned treeEdge
    have third := tuplePush_dictionaryFrame (second.trans (first.trans typed)) parentPush
    have last := tuplePush_dictionaryFrame (third.trans (second.trans (first.trans typed))) childPush
    exact last.trans (third.trans (second.trans first))

end LNF.Reducible.DfsD3
