module

public import LNF.Reducible.SourceTreeEdgeConsistency

public section

/-! Reverse incidence for the actual fresh-node and edge payloads.
    Only BEFORE payloads and executed runs are assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SnapshotParentChildReverse (children : Int → Option (List Value))
    (parents : Int → Option Value) : Prop :=
  ∀ target source, parents target = some (.integer source) →
    ∃ values, children source = some values ∧ .integer target ∈ values

theorem snapshotParentChildReverse_freshNode
    {children : Int → Option (List Value)} {parents : Int → Option Value}
    {node root : Int} {rootValues : List Value}
    (reverse : SnapshotParentChildReverse children parents)
    (childAbsent : children node = none) (rootData : children root = some rootValues) :
    SnapshotParentChildReverse
      (snapshotListDataSet (snapshotListDataSet children node []) root (rootValues ++ [.integer node]))
      (fun current => if current = node then some (.integer root) else parents current) := by
  have different : node ≠ root := by intro same; rw [same,rootData] at childAbsent; cases childAbsent
  intro target source parent
  by_cases fresh : target = node
  · subst target
    have same : source = root := Value.integer.inj (Option.some.inj (by simpa using parent.symm))
    subst source
    exact ⟨rootValues ++ [.integer node],by simp [snapshotListDataSet],by simp⟩
  · have oldParent : parents target = some (.integer source) := by simpa only [fresh,ite_false] using parent
    obtain ⟨values,row,member⟩ := reverse target source oldParent
    have notNode : source ≠ node := by intro same; rw [same,childAbsent] at row; cases row
    by_cases atRoot : source = root
    · subst source
      have same : values = rootValues := Option.some.inj (row.symm.trans rootData)
      subst values
      exact ⟨rootValues ++ [.integer node],by simp [snapshotListDataSet],List.mem_append_left _ member⟩
    · exact ⟨values,by simpa only [snapshotListDataSet,atRoot,notNode,ite_false] using row,member⟩

theorem snapshotParentChildReverse_addEdge
    {children : Int → Option (List Value)} {parents : Int → Option Value}
    {root source target : Int} {rootValues sourceValues : List Value}
    (reverse : SnapshotParentChildReverse children parents)
    (rootData : children root = some rootValues) (sourceData : children source = some sourceValues) :
    SnapshotParentChildReverse
      (snapshotAddEdgeChildren children root source target rootValues sourceValues)
      (snapshotAddEdgeParents parents root source target) := by
  by_cases virtual : source = root
  · simpa only [snapshotAddEdgeChildren,snapshotAddEdgeParents,virtual,ite_true] using reverse
  · intro child parent actual
    by_cases changed : child = target
    · subst child
      have same : parent = source := Value.integer.inj (Option.some.inj (by
        simpa only [snapshotAddEdgeParents,virtual,ite_false,ite_true] using actual.symm))
      subst parent
      exact ⟨sourceValues ++ [.integer target],by simp [snapshotAddEdgeChildren,virtual,snapshotListDataSet],by simp⟩
    · have oldParent : parents child = some (.integer parent) := by
        simpa only [snapshotAddEdgeParents,virtual,changed,ite_false] using actual
      obtain ⟨values,row,member⟩ := reverse child parent oldParent
      by_cases atSource : parent = source
      · subst parent
        have same : values = sourceValues := Option.some.inj (row.symm.trans sourceData)
        subst values
        exact ⟨sourceValues ++ [.integer target],by simp [snapshotAddEdgeChildren,virtual,snapshotListDataSet],List.mem_append_left _ member⟩
      · by_cases atRoot : parent = root
        · subst parent
          have same : values = rootValues := Option.some.inj (row.symm.trans rootData)
          subst values
          have different : Value.integer child ≠ .integer target := by intro same; exact changed (Value.integer.inj same)
          exact ⟨rootValues.erase (.integer target),by simp [snapshotAddEdgeChildren,virtual,snapshotListDataSet,atSource],
            (List.mem_erase_of_ne different).mpr member⟩
        · exact ⟨values,by simpa only [snapshotAddEdgeChildren,virtual,snapshotListDataSet,atSource,atRoot,ite_false] using row,member⟩

theorem sourceTreeAddNode_parentChildReverse {before after : OwnedHeap} {tree children intervals reverse graph cell parents roots : Nat}
    {node root : Int} {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (treeTyped : ∃ entries order, before.heap tree = some (.attributes entries order))
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (rootsRead : readAttribute before.heap (.reference tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (childrenView : SnapshotDictionaryLists before.heap children childData childOrder)
    (childAbsent : childData node = none) (parentAbsent : parentData node = none)
    (rootData : childData root = some rootValues)
    (reverseIncidence : SnapshotParentChildReverse childData parentData)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    ∃ childAfter : Int → Option (List Value), ∃ parentAfter : Int → Option Value,
      SnapshotDictionaryLists after.heap children childAfter (childOrder ++ [node]) ∧
      after.heap parents = some (.dictionary parentAfter (parentOrder ++ [node])) ∧
      SnapshotParentChildReverse childAfter parentAfter := by
  obtain ⟨childrenResult,parentsResult,_,_⟩ := sourceTreeAddNode_data storage treeTyped rootRead parentRead
    rootsRead parentTyped rootsTyped childrenView childAbsent parentAbsent rootData run
  exact ⟨_,_,childrenResult,parentsResult,
    snapshotParentChildReverse_freshNode reverseIncidence childAbsent rootData⟩

theorem sourceTreeAddEdge_parentChildReverse {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph parents roots : Nat} {source target root : Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues sourceValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (successorField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (rootsField : readAttribute before.heap (.reference tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (view : SnapshotDictionaryLists before.heap children childData childOrder)
    (rootData : childData root = some rootValues) (sourceData : childData source = some sourceValues)
    (reverseIncidence : SnapshotParentChildReverse childData parentData)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) :
    ∃ childAfter : Int → Option (List Value), ∃ parentAfter : Int → Option Value,
      SnapshotDictionaryLists after children childAfter childOrder ∧
      after parents = some (.dictionary parentAfter parentOrder) ∧
      SnapshotParentChildReverse childAfter parentAfter := by
  obtain ⟨_,childrenResult,parentsResult⟩ := sourceTreeAddEdge_data storage successorField parentField
    rootsField parentTyped rootsTyped view rootData sourceData run
  exact ⟨_,_,childrenResult,parentsResult,
    snapshotParentChildReverse_addEdge reverseIncidence rootData sourceData⟩

end LNF.Reducible.DfsD3
