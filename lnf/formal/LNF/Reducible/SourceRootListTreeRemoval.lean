module

public import LNF.Reducible.SourceRootListNodeMemory

public section

/-! Actual Tree removal preserves root_succ real labels. Real child-list
    mutations are separated by source-derived roles; virtual erase is literal. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem rootArrayAppend_other {before : OwnedHeap} {after : Heap} {address roots : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (rootOwned : before.owners roots = some .rootChildren)
    (different : .rootChildren ≠ role) (run : arrayAppend before.heap (.reference address) value = some after) :
    after roots = before.heap roots := by
  have actual := run
  cases typed : before.heap address <;> simp [arrayAppend,typed] at run
  rename_i object
  cases object <;> try simp at run
  exact arrayAppend_roleFrame typed owned actual roots _ rootOwned different

theorem rootArrayRemove_other {before : OwnedHeap} {after : Heap} {address roots : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (rootOwned : before.owners roots = some .rootChildren)
    (different : .rootChildren ≠ role) (run : arrayRemove before.heap (.reference address) value = some after) :
    after roots = before.heap roots := by
  cases typed : before.heap address <;> simp [arrayRemove,typed] at run
  rename_i object
  cases object <;> try simp at run
  obtain ⟨present,equal⟩ := run
  rw [← equal]
  exact replaceOwned_roleFrame _ owned roots _ rootOwned different

theorem treeRemoveCore_rootNodeMemory {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph roots : Nat}
    {label : N → Int} {root source target : N}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (memory : RootListNodeMemory before tree roots label root)
    (run : TreeRemoveCoreRun before.heap (.reference tree) (label source) (label target) (label root) after) :
    RootListNodeMemory ⟨after,before.owners⟩ tree roots label root := by
  have field := (treeRemoveWrite_attribute_frame "root_succ" (TreeRemoveWriteRun.run run (.done _))).trans memory.field
  obtain ⟨values,typed,domain⟩ := memory.contents
  refine ⟨field,memory.owned,?_⟩
  cases run with
  | virtualSkip => exact ⟨values,typed,domain⟩
  | virtualErase header virtual rootRead present erase =>
    have reference : _ = Value.reference roots := Option.some.inj (rootRead.symm.trans memory.field)
    rw [reference] at erase
    refine ⟨values.erase (.integer (label target)),?_,realNodeValues_erase domain⟩
    rw [arrayRemove_result typed erase]
    simp [replaceObject]
  | @real rootChildren dictionary h1 h2 finalHeap header nonVirtual rootRead append erase parentRead assign =>
    have same := Option.some.inj (header.successorRead.symm.trans succField)
    have childRead := header.childrenRead
    rw [same] at rootRead childRead
    obtain ⟨rootAddress,rootValues,rootReference,rootOwner,rootTyped⟩ := storage.core.children.cells (label root) _ rootRead
    obtain ⟨childAddress,childValues,childReference,childOwner,childTyped⟩ := storage.core.children.cells (label source) _ childRead
    rw [rootReference] at append
    rw [childReference] at erase
    have first := rootArrayAppend_other rootOwner memory.owned (by intro equal; cases equal) append
    have second := rootArrayRemove_other (before := ⟨h1,before.owners⟩) childOwner memory.owned (by intro equal; cases equal) erase
    have currentTyped := second.trans (first.trans typed)
    have third := dictionaryWrite_array_frame currentTyped assign
    exact ⟨values,third.trans currentTyped,domain⟩

theorem sourceTreeRemoveEdge_rootNodeMemory {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph roots : Nat}
    {label : N → Int} {root source target : N}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (memory : RootListNodeMemory before tree roots label root)
    (run : SourceDefaultTreeRemoveEdgeRun before.heap tree (label source) (label target) (label root) after) :
    RootListNodeMemory ⟨after,before.owners⟩ tree roots label root := by
  cases run with
  | returned body => exact treeRemoveCore_rootNodeMemory storage succField memory body

end LNF.Reducible.DfsD3
