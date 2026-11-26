module

public import LNF.Reducible.SourceRebuildChildPop

public section

/-! Parent assignment in actual default add_node, followed by the virtual-root
    edge branch and actual tuple pushes. BEFORE field reads only. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem allocate_attributeRead {before after : OwnedHeap}
    {address tree : Nat} {role : StorageRole} {object : Object} {name : String} {value : Value}
    (read : readAttribute before.heap (.reference tree) name = some value)
    (run : allocateOwned before address role object = some after) :
    readAttribute after.heap (.reference tree) name = some value := by
  cases typed : before.heap tree <;> simp [readAttribute,typed] at read
  rename_i oldObject
  cases oldObject <;> simp [readAttribute] at read
  rename_i entries order
  have frame := allocateOwned_existingObjects run tree (.attributes entries order) typed
  simpa [readAttribute,frame,typed] using read

theorem sourceTreeAddNode_parentWrites {before after : OwnedHeap}
    {tree children cell parents : Nat} {node root : Int}
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    readAttribute after.heap (.reference tree) "virtual_root" = some (.integer root) ∧
      ∃ entries order, after.heap parents = some (.dictionary entries order) ∧
        entries node = some (.integer root) := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap rhs appendRoot rootChildren actualParents
      allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain
      rootList append checkFalse =>
    have rootAllocated := allocate_attributeRead rootRead allocate
    have rhsSame : rhs = .integer root := Option.some.inj (rhsRoot.symm.trans rootAllocated)
    subst rhs
    have parentAllocated := allocate_attributeRead parentRead allocate
    have parentChild := (dictionaryWrite_attribute_read _ _ _ _ _ _ _ childAssign).trans parentAllocated
    have parentsSame : actualParents = parents := by
      exact Value.reference.inj (Option.some.inj (parentField.symm.trans parentChild))
    subst actualParents
    obtain ⟨entries,order,typed⟩ := dictionaryWrite_beforeType parentAssign
    have written := dictionaryWrite_dictionary _ _ parents entries order node (.integer root) typed parentAssign
    have mutation := arrayAppend_mutation _ _ _ _ append
    have finalDictionary := (arrayMutation_dictionary _ _ mutation parents _ _ written).trans written
    have rootChild := (dictionaryWrite_attribute_read _ _ _ _ _ _ _ childAssign).trans rootAllocated
    have rootParent := (dictionaryWrite_attribute_read _ _ _ _ _ _ _ parentAssign).trans rootChild
    have rootFinal := (arrayMutation_attribute_read _ _ mutation (.reference tree) "virtual_root").trans rootParent
    exact ⟨rootFinal,_,_,finalDictionary,by simp⟩

theorem sourceTreeAddEdge_virtualMutation {heap after : Heap} {tree : Nat}
    {source target root : Int}
    (virtualRead : readAttribute heap (.reference tree) "virtual_root" = some (.integer source))
    (run : SourceDefaultTreeAddEdgeRun heap tree source target root after) :
    ArrayMutation heap after := by
  cases run with
  | virtualReturn header virtual rootRead append => exact arrayAppend_mutation _ _ _ _ append
  | realReturn different body depthFalse checkFalse =>
    have rootSame : root = source := by
      cases body with
      | virtualAppend header => exact Value.integer.inj (Option.some.inj (header.rootRead.symm.trans virtualRead))
      | real header => exact Value.integer.inj (Option.some.inj (header.rootRead.symm.trans virtualRead))
    exact False.elim (different rootSame.symm)

theorem sourceRebuildDescend_virtualParentWrites {before after : OwnedHeap}
    {tree children stack parents : Nat} {parent child : Int} {pre : Value}
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer parent))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    ∃ entries order, after.heap parents = some (.dictionary entries order) ∧
      entries child = some (.integer parent) ∧
      readSubscript after.heap (.reference parents) (.integer child) = some (.integer parent) := by
  cases run with
  | descend treeNode treeEdge parentPush childPush =>
    obtain ⟨rootAfter,entries,order,typed,written⟩ := sourceTreeAddNode_parentWrites rootRead parentRead treeNode
    have mutation := sourceTreeAddEdge_virtualMutation rootAfter treeEdge
    have edgeTyped := (arrayMutation_dictionary _ _ mutation parents entries order typed).trans typed
    have parentTyped := sourceRebuildTuplePush_dictionaryFrame edgeTyped parentPush
    have childTyped := sourceRebuildTuplePush_dictionaryFrame parentTyped childPush
    exact ⟨entries,order,childTyped,written,by simp [readSubscript,childTyped,written]⟩

end LNF.Reducible.DfsD3
