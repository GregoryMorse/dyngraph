module

public import LNF.Reducible.SourceRootListTreeAddition

public section

/-! Both literal first/index+1 ordered additions retain the separate root list
    and derive real labels from its actual insert/take/drop and foreign writes. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem rootOrderedInsert_other {before : OwnedHeap} {after : Heap} {address roots : Nat} {role : StorageRole}
    {method : OrderedTreeInsertion} {target : Int}
    (owned : before.owners address = some role) (rootOwned : before.owners roots = some .rootChildren)
    (different : .rootChildren ≠ role) (run : orderedTreeInsert before.heap (.reference address) method target = some after) :
    after roots = before.heap roots := by
  have insert : ∃ index, arrayInsertAt before.heap (.reference address) index (.integer target) = some after := by
    cases method with
    | first => exact ⟨0,run⟩
    | after previous =>
      cases found : arrayFirstIndex before.heap (.reference address) (.integer previous) <;> simp [orderedTreeInsert,found] at run
      exact ⟨_,run⟩
  obtain ⟨index,actual⟩ := insert
  cases typed : before.heap address <;> simp [arrayInsertAt,typed] at actual
  rename_i object
  cases object <;> try simp at actual
  rw [← actual]
  exact replaceOwned_roleFrame _ owned roots _ rootOwned different

theorem sourceOrderedTreeAdd_rootNodeMemory {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph roots : Nat}
    {label : N → Int} {root source target : N} {method : OrderedTreeInsertion}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (succField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (memory : RootListNodeMemory before tree roots label root) (realTarget : target ≠ root)
    (run : SourceDefaultOrderedTreeAddRun method before.heap tree (label source) (label target) (label root) after) :
    RootListNodeMemory ⟨after,before.owners⟩ tree roots label root := by
  obtain ⟨attributes,attributeOrder,treeTyped⟩ := storage.core.fields.attributes
  have objectFrame := sourceOrderedTreeAdd_attributeFrame storage treeTyped run
  have field : readAttribute after (.reference tree) "root_succ" = some (.reference roots) := by
    simpa only [readAttribute,objectFrame] using memory.field
  obtain ⟨values,typed,domain⟩ := memory.contents
  refine ⟨field,memory.owned,?_⟩
  cases run with
  | @virtualReturn firstHeap erasedHeap finalHeap rootReceiver dictionary childrenReceiver secondDictionary secondReceiver header virtual rootField firstInsert firstSuccessors firstChildren erase secondSuccessors secondChildren secondInsert =>
    have rootReference : rootReceiver = .reference roots := Option.some.inj (rootField.symm.trans memory.field)
    rw [rootReference] at firstInsert
    obtain ⟨index,indexRun,firstResult⟩ := orderedTreeInsert_result typed firstInsert
    have firstTyped : firstHeap roots = some (.array (insertedValues values (.integer (label target)) index)) := by
      rw [firstResult]; simp [replaceObject]
    have firstDomain := realNodeValues_insertNode domain realTarget (index := index)
    have s1 := maintainedStorage_array storage (orderedTreeInsert_mutation firstInsert)
    have field1 := (arrayMutation_attribute_read _ _ (orderedTreeInsert_mutation firstInsert) (.reference tree) "succ").trans succField
    have same1 := Option.some.inj (firstSuccessors.symm.trans field1)
    rw [same1] at firstChildren
    obtain ⟨address1,values1,reference1,owned1,typed1⟩ := s1.core.children.cells (label source) _ firstChildren
    rw [reference1] at erase
    have second := rootArrayRemove_other (before := ⟨firstHeap,before.owners⟩) owned1 memory.owned (by intro equal; cases equal) erase
    have s2 := maintainedStorage_array s1 (arrayRemove_mutation _ _ _ _ erase)
    have field2 := (arrayMutation_attribute_read _ _ (arrayRemove_mutation _ _ _ _ erase) (.reference tree) "succ").trans field1
    have same2 := Option.some.inj (secondSuccessors.symm.trans field2)
    rw [same2] at secondChildren
    obtain ⟨address2,values2,reference2,owned2,typed2⟩ := s2.core.children.cells (label source) _ secondChildren
    rw [reference2] at secondInsert
    have third := rootOrderedInsert_other (before := ⟨erasedHeap,before.owners⟩) owned2 memory.owned (by intro equal; cases equal) secondInsert
    exact ⟨_,third.trans (second.trans firstTyped),firstDomain⟩
  | @realReturn firstHeap secondHeap finalHeap rootValue rootChildren sourceChildren successorDictionary parentDictionary header nonVirtual firstSuccessors rootRead rootLookup erase secondSuccessors sourceLookup insert parentField parentWrite depthFalse checkFalse =>
    have same1 := Option.some.inj (firstSuccessors.symm.trans succField)
    rw [same1] at rootLookup
    obtain ⟨rootAddress,rootValues,rootReference,rootOwner,rootTyped⟩ := storage.core.children.cells (label root) _ rootLookup
    rw [rootReference] at erase
    have first := rootArrayRemove_other rootOwner memory.owned (by intro equal; cases equal) erase
    have s1 := maintainedStorage_array storage (arrayRemove_mutation _ _ _ _ erase)
    have field1 := (arrayMutation_attribute_read _ _ (arrayRemove_mutation _ _ _ _ erase) (.reference tree) "succ").trans succField
    have same2 := Option.some.inj (secondSuccessors.symm.trans field1)
    rw [same2] at sourceLookup
    obtain ⟨address,contents,reference,owned,currentTyped⟩ := s1.core.children.cells (label source) _ sourceLookup
    rw [reference] at insert
    have second := rootOrderedInsert_other (before := ⟨firstHeap,before.owners⟩) owned memory.owned (by intro equal; cases equal) insert
    have rootNow := second.trans (first.trans typed)
    exact ⟨values,(dictionaryWrite_array_frame rootNow parentWrite).trans rootNow,domain⟩

theorem sourceOrderedTreeAdd_rootNodeMemory_fromHierarchy {before : OwnedHeap} {after : Heap} {layout : ChildLayout N}
    {parents intervals reverse graph roots : Nat} {root source target : N} {tree : HybridTree N} {method : OrderedTreeInsertion}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents root tree)
    (rootsMemory : RootListNodeMemory before layout.tree roots layout.label root)
    (run : SourceDefaultOrderedTreeAddRun method before.heap layout.tree (layout.label source) (layout.label target) (layout.label root) after) :
    RootListNodeMemory ⟨after,before.owners⟩ layout.tree roots layout.label root := by
  have unparented := sourceOrderedTreeAdd_unparented memory run
  have realTarget : target ≠ root := by intro same; rw [same,memory.rootNil] at unparented; cases unparented
  exact sourceOrderedTreeAdd_rootNodeMemory storage memory.hierarchy.children.fieldRead rootsMemory realTarget run

end LNF.Reducible.DfsD3
