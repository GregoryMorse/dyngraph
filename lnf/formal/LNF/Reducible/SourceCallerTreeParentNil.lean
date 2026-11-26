module

public import LNF.Reducible.SourceCallerConstructorParentNil

public section

/-! Actual Tree guards and nil values. Add-edge and remove-node exclude the
    virtual target from their own reads. Remove-edge needs semantic children;
    membership alone does not exclude a malformed virtual-root child. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem parentNilContents_view {heap : Heap} {tree : Value} {root : Int}
    (view : ParentDictionaryView heap tree) (nilParents : ParentNilContents heap view.address root) :
    view.entries root = some .none ∧ ∀ key, view.entries key = some .none → key = root := by
  have reads := parentNilContents_read nilParents
  refine ⟨?_,?_⟩
  · simpa [parentDictionary_lookup view] using reads.1
  · intro key read
    apply reads.2 key
    simpa [parentDictionary_lookup view] using read

theorem treeAddHeader_target_notRoot {heap : Heap} {tree : Value} {target root : Int}
    (view : ParentDictionaryView heap tree) (nilParents : ParentNilContents heap view.address root)
    (header : TreeAddHeader heap tree target root) : target ≠ root := by
  have same : header.parentDictionary = .reference view.address := Option.some.inj (header.parentRead.symm.trans view.fieldRead)
  have read := header.unparented
  rw [same] at read
  intro equal
  subst target
  rw [(parentNilContents_read nilParents).1] at read
  cases read

theorem sourceTreeAddEdge_parentNil {heap after : Heap} {tree : Nat} {source target root : Int}
    (view : ParentDictionaryView heap (.reference tree)) (nilParents : ParentNilContents heap view.address root)
    (run : SourceDefaultTreeAddEdgeRun heap tree source target root after) : ParentNilContents after view.address root := by
  have old := parentNilContents_view view nilParents
  have core : TreeAddCoreRun heap (.reference tree) source target root after := by
    cases run with
    | virtualReturn header virtual rootRead append => exact .virtualAppend header virtual rootRead append
    | realReturn different body depthFalse checkFalse => exact body
  have realTarget : target ≠ root := by
    cases core with
    | virtualAppend header => exact treeAddHeader_target_notRoot view nilParents header
    | real header => exact treeAddHeader_target_notRoot view nilParents header
  obtain ⟨next,address,effect⟩ := treeAddCore_parent source target root view core
  refine ⟨next.entries,next.order,by simpa [address] using next.dictionary,?_,?_⟩
  · rw [effect root]
    simp [Ne.symm realTarget,old.1]
  · intro key read
    rw [effect key] at read
    by_cases same : key = target
    · simp [same] at read
    · apply old.2 key
      simpa [same] using read

theorem sourceTreeRemoveNode_nilRoot_guard {heap : Heap} {tree parents : Nat} {root : Int}
    (parentField : readAttribute heap (.reference tree) "pred" = some (.reference parents))
    (rootField : readAttribute heap (.reference tree) "virtual_root" = some (.integer root))
    (nilParents : ParentNilContents heap parents root) : sourceTreeRemoveNodeGuard heap tree root ≠ some true := by
  have anchor := (parentNilContents_read nilParents).1
  cases field : readAttribute heap (.reference tree) "succ" with
  | none => simp [sourceTreeRemoveNodeGuard,field]
  | some successors =>
    cases row : readSubscript heap successors (.integer root) with
    | none => simp [sourceTreeRemoveNodeGuard,field,row]
    | some children =>
      cases length : sourceArrayLength heap children with
      | none => simp [sourceTreeRemoveNodeGuard,field,row,length]
      | some size =>
        by_cases empty : size = .integer 0
        · simp [sourceTreeRemoveNodeGuard,field,row,length,empty,parentField,anchor,rootField]
        · simp [sourceTreeRemoveNodeGuard,field,row,length,empty]

theorem sourceTreeRemoveNode_nilRoot_notRemoved {before after : OwnedHeap} {tree children parents : Nat} {node root : Int}
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (rootField : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (nilParents : ParentNilContents before.heap parents root)
    (run : SourceDefaultTreeRemoveNodeRun tree children node before after) : node ≠ root := by
  intro same
  subst node
  cases run with
  | remove guard childField childDelete parentRead parentDelete successors rootRead rootList erase depthFalse checkFalse =>
    exact sourceTreeRemoveNode_nilRoot_guard parentField rootField nilParents guard

theorem sourceTreeRemoveNode_parentNil {before after : OwnedHeap} {tree children intervals reverse graph parents : Nat} {node root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (rootField : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (nilParents : ParentNilContents before.heap parents root)
    (run : SourceDefaultTreeRemoveNodeRun tree children node before after) : ParentNilContents after.heap parents root := by
  have realNode := sourceTreeRemoveNode_nilRoot_notRemoved parentField rootField nilParents run
  have owned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
  have different : parents ≠ children := storage_roles_separate before.owners parents children _ _ owned
    (childRegistry_dictionaryOwned storage.core.children) (by decide)
  obtain ⟨entries,order,typed,anchor,onlyRoot⟩ := nilParents
  obtain ⟨attributes,attributeOrder,treeTyped⟩ := storage.core.fields.attributes
  cases run with
  | @remove childHeap parentHeap afterHeap actualParents actualRoot rootChildren guard childField childDelete actualParent parentDelete successors rootRead rootList erase depthFalse checkFalse =>
    have treeFrame := dictionaryMutation_attributeObjectFrame treeTyped (dictionaryDelete_mutation childDelete)
    have field : readAttribute childHeap (.reference tree) "pred" = some (.reference parents) := by
      simpa only [readAttribute,treeFrame] using parentField
    have same : actualParents = parents := Value.reference.inj (Option.some.inj (actualParent.symm.trans field))
    subst actualParents
    have current := (dictionaryDelete_addressFrame childDelete different).trans typed
    have result := dictionaryDelete_result current parentDelete
    have output : parentHeap parents = some (.dictionary (fun key => if key = node then none else entries key) (order.erase node)) := by
      rw [result]
      exact replaceObject_at _ _ _
    refine ⟨(fun key => if key = node then none else entries key),order.erase node,
      (arrayMutation_dictionary _ _ (arrayRemove_mutation _ _ _ _ erase) _ _ _ output).trans output,?_,?_⟩
    · simp [Ne.symm realNode,anchor]
    · intro key read
      by_cases selected : key = node
      · simp [selected] at read
      · apply onlyRoot key
        simpa [selected] using read

universe u
variable {N : Type u}

theorem sourceTreeRemoveEdge_target_notRoot {state : OwnedHeap} {after : Heap} {layout : ChildLayout N} {parents : Nat} {root source target : N} {tree : HybridTree N}
    (before : GraphHierarchy state layout parents root tree)
    (run : SourceDefaultTreeRemoveEdgeRun state.heap layout.tree (layout.label source) (layout.label target) (layout.label root) after) : target ≠ root := by
  have writes : TreeRemoveWriteRun state.heap (.reference layout.tree) (layout.label source) (layout.label target) (layout.label root) after := by
    cases run with
    | returned body depthFalse checkFalse => exact .run body (.done _)
  have read := graphRemove_parentRead before source target after writes
  intro same
  rw [same,before.rootNil] at read
  cases read

theorem sourceTreeRemoveEdge_parentNil {state : OwnedHeap} {after : Heap} {layout : ChildLayout N} {parents : Nat} {root source target : N} {tree : HybridTree N}
    (before : GraphHierarchy state layout parents root tree)
    (nilParents : ParentNilContents state.heap parents (layout.label root))
    (run : SourceDefaultTreeRemoveEdgeRun state.heap layout.tree (layout.label source) (layout.label target) (layout.label root) after) :
    ParentNilContents after parents (layout.label root) := by
  have realTarget := sourceTreeRemoveEdge_target_notRoot before run
  have realLabel : layout.label target ≠ layout.label root := fun same => realTarget (layout.label_injective same)
  obtain ⟨view,address⟩ := graphHierarchy_parentView before
  have viewNil : ParentNilContents state.heap view.address (layout.label root) := by simpa [address] using nilParents
  have old := parentNilContents_view view viewNil
  have core : TreeRemoveCoreRun state.heap (.reference layout.tree) (layout.label source) (layout.label target) (layout.label root) after := by
    cases run with
    | returned body depthFalse checkFalse => exact body
  obtain ⟨next,nextAddress,effect⟩ := treeRemoveCore_parent _ _ _ view core
  refine ⟨next.entries,next.order,by simpa [nextAddress,address] using next.dictionary,?_,?_⟩
  · rw [effect (layout.label root)]
    simp [Ne.symm realLabel,old.1]
  · intro key read
    rw [effect key] at read
    by_cases virtual : layout.label source = layout.label root
    · apply old.2 key
      simpa [virtual] using read
    · by_cases selected : key = layout.label target
      · simp [virtual,selected] at read
      · apply old.2 key
        simpa [virtual,selected] using read

end LNF.Reducible.DfsD3
