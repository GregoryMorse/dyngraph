module

public import LNF.Reducible.SourceRootListTreeRemoval

public section

/-! Actual default Tree addition changes root_succ only by virtual append;
    the appended semantic target is real. Other child writes are role-separated. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem treeAddCore_rootNodeMemory {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph roots : Nat}
    {label : N → Int} {root source target : N}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (memory : RootListNodeMemory before tree roots label root) (realTarget : target ≠ root)
    (run : TreeAddCoreRun before.heap (.reference tree) (label source) (label target) (label root) after) :
    RootListNodeMemory ⟨after,before.owners⟩ tree roots label root := by
  have field := (treeAddCore_attribute_frame "root_succ" run).trans memory.field
  obtain ⟨values,typed,domain⟩ := memory.contents
  refine ⟨field,memory.owned,?_⟩
  cases run with
  | virtualAppend header virtual rootRead append =>
    have reference : _ = Value.reference roots := Option.some.inj (rootRead.symm.trans memory.field)
    rw [reference] at append
    refine ⟨values ++ [.integer (label target)],?_,realNodeValues_appendNode domain realTarget⟩
    rw [arrayAppend_result typed append]
    simp [replaceObject]
  | @real successorDictionary rootChildren childrenReceiver dictionary h1 h2 finalHeap header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
    have same := Option.some.inj (successorRead.symm.trans succField)
    rw [same] at rootRead
    obtain ⟨rootAddress,rootValues,rootReference,rootOwner,rootTyped⟩ := storage.core.children.cells (label root) _ rootRead
    rw [rootReference] at erase
    have first := rootArrayRemove_other rootOwner memory.owned (by intro equal; cases equal) erase
    have current := maintainedStorage_array storage (arrayRemove_mutation _ _ _ _ erase)
    have currentField := (arrayMutation_attribute_read _ _ (arrayRemove_mutation _ _ _ _ erase) (.reference tree) "succ").trans succField
    have same2 := Option.some.inj (successorRead.symm.trans succField)
    rw [same2] at childrenRead
    obtain ⟨childAddress,childValues,childReference,childOwner,childTyped⟩ := current.core.children.cells (label source) _ childrenRead
    rw [childReference] at append
    have second := rootArrayAppend_other (before := ⟨h1,before.owners⟩) childOwner memory.owned (by intro equal; cases equal) append
    have currentTyped := second.trans (first.trans typed)
    exact ⟨values,(dictionaryWrite_array_frame currentTyped assign).trans currentTyped,domain⟩

theorem sourceTreeAddEdge_rootNodeMemory {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph roots : Nat}
    {label : N → Int} {root source target : N}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (memory : RootListNodeMemory before tree roots label root) (realTarget : target ≠ root)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree (label source) (label target) (label root) after) :
    RootListNodeMemory ⟨after,before.owners⟩ tree roots label root := by
  cases run with
  | virtualReturn header virtual rootRead append => exact treeAddCore_rootNodeMemory storage succField memory realTarget (.virtualAppend header virtual rootRead append)
  | realReturn different body => exact treeAddCore_rootNodeMemory storage succField memory realTarget body

end LNF.Reducible.DfsD3
