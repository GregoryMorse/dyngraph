module

public import LNF.Reducible.SourceRebuildDescentConsistency

public section

/-! Exact missing-key domains follow from executed constructor/node/edge writes.
    These partial native rows support the visited/pending freshness induction;
    they do not assume a completed AFTER DFS or a constructed vertex universe. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SnapshotSameChildParentKeys (children : Int → Option (List Value))
    (parents : Int → Option Value) : Prop :=
  ∀ key, children key = none ↔ parents key = none

theorem snapshotChildData_freshKeyDomain {children : Int → Option (List Value)}
    {node root : Int} {rootValues : List Value}
    (rootData : children root = some rootValues) :
    ∀ key, snapshotListDataSet (snapshotListDataSet children node []) root
      (rootValues ++ [.integer node]) key = none ↔ key ≠ node ∧ children key = none := by
  intro key
  by_cases atRoot : key = root
  · simp only [snapshotListDataSet,atRoot,ite_true,rootData,Option.some_ne_none,and_false]
  · by_cases atNode : key = node
    · subst key
      simp [snapshotListDataSet,atRoot]
    · simp [snapshotListDataSet,atRoot,atNode]

theorem snapshotChildData_addEdge_keyDomain {children : Int → Option (List Value)}
    {root source target : Int} {rootValues sourceValues : List Value}
    (rootData : children root = some rootValues) (sourceData : children source = some sourceValues) :
    ∀ key, snapshotAddEdgeChildren children root source target rootValues sourceValues key = none ↔ children key = none := by
  intro key
  by_cases virtual : source = root
  · simp only [snapshotAddEdgeChildren,virtual,ite_true]
  · by_cases atSource : key = source
    · subst key
      simp [snapshotAddEdgeChildren,virtual,snapshotListDataSet,sourceData]
    · by_cases atRoot : key = root
      · subst key
        simp [snapshotAddEdgeChildren,virtual,snapshotListDataSet,atSource,rootData]
      · simp only [snapshotAddEdgeChildren,virtual,ite_false,snapshotListDataSet,atSource,atRoot]

theorem snapshotParentData_addEdge_keyDomain {parents : Int → Option Value}
    {root source target : Int} (unparented : parents target = some (.integer root)) :
    ∀ key, snapshotAddEdgeParents parents root source target key = none ↔ parents key = none := by
  intro key
  by_cases virtual : source = root
  · simp only [snapshotAddEdgeParents,virtual,ite_true]
  · by_cases atTarget : key = target
    · subst key
      simp [snapshotAddEdgeParents,virtual,unparented]
    · simp only [snapshotAddEdgeParents,virtual,ite_false,atTarget]

theorem sourceTreeAddNode_childParentKeyDomain {before after : OwnedHeap} {tree children intervals reverse graph cell parents roots : Nat}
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
    (sameKeys : SnapshotSameChildParentKeys childData parentData)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    ∃ childAfter : Int → Option (List Value), ∃ parentAfter : Int → Option Value,
      SnapshotDictionaryLists after.heap children childAfter (childOrder ++ [node]) ∧
      after.heap parents = some (.dictionary parentAfter (parentOrder ++ [node])) ∧
      (∀ key, childAfter key = none ↔ key ≠ node ∧ childData key = none) ∧
      (∀ key, parentAfter key = none ↔ key ≠ node ∧ parentData key = none) ∧
      SnapshotSameChildParentKeys childAfter parentAfter := by
  obtain ⟨childrenResult,parentsResult,_,_⟩ := sourceTreeAddNode_data storage treeTyped rootRead parentRead
    rootsRead parentTyped rootsTyped childrenView childAbsent parentAbsent rootData run
  have childDomain := snapshotChildData_freshKeyDomain (node := node) rootData
  have parentDomain : ∀ key, (if key = node then some (.integer root) else parentData key) = none ↔
      key ≠ node ∧ parentData key = none := by
    intro key
    by_cases same : key = node <;> simp [same]
  refine ⟨_,_,childrenResult,parentsResult,childDomain,parentDomain,?_⟩
  intro key
  exact (childDomain key).trans ((and_congr_right (fun _ => sameKeys key)).trans (parentDomain key).symm)

theorem sourceTreeAddEdge_childParentKeyDomain {before : OwnedHeap} {after : Heap}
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
    (sameKeys : SnapshotSameChildParentKeys childData parentData)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) :
    ∃ childAfter : Int → Option (List Value), ∃ parentAfter : Int → Option Value,
      SnapshotDictionaryLists after children childAfter childOrder ∧
      after parents = some (.dictionary parentAfter parentOrder) ∧
      (∀ key, childAfter key = none ↔ childData key = none) ∧
      (∀ key, parentAfter key = none ↔ parentData key = none) ∧
      SnapshotSameChildParentKeys childAfter parentAfter := by
  obtain ⟨unparented,childrenResult,parentsResult⟩ := sourceTreeAddEdge_data storage successorField parentField
    rootsField parentTyped rootsTyped view rootData sourceData run
  have childDomain := snapshotChildData_addEdge_keyDomain (target := target) rootData sourceData
  have parentDomain := snapshotParentData_addEdge_keyDomain (source := source) unparented
  refine ⟨_,_,childrenResult,parentsResult,childDomain,parentDomain,?_⟩
  intro key
  exact (childDomain key).trans ((sameKeys key).trans (parentDomain key).symm)

theorem sourceTreeConstructor_childParentKeyDomain {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool}
    (run : SourceTreeConstructorRun layout root check depth before after) :
    ∃ childData : Int → Option (List Value), ∃ parentData : Int → Option Value,
      SnapshotDictionaryLists after.heap layout.successors childData [root] ∧
      after.heap layout.parents = some (.dictionary parentData [root]) ∧
      (∀ key, childData key = none ↔ key ≠ root) ∧
      SnapshotSameChildParentKeys childData parentData := by
  obtain ⟨childrenResult,parentsResult,_,_⟩ := sourceTreeConstructor_childParentConsistency run
  refine ⟨_,_,childrenResult,parentsResult,?_,?_⟩
  · intro key
    by_cases same : key = root <;> simp [same]
  · intro key
    by_cases same : key = root <;> simp [same]

end LNF.Reducible.DfsD3
